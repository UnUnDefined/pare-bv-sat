//! Universal reduction-law discovery matching `tools/pare_fold_search.py`.
//!
//! Given a fold step `F(acc, elem)` (with optional invariant `k`), discovers:
//! 1. Early-exit absorber `z`: `F(z, x) == z`
//! 2. Associative block-merge operator `G`:
//!    `F(F(s, x), y) == F(s, G(x, y))` and `G(G(x, y), z) == G(x, G(y, z))`
//!
//! Accelerated via nanosecond concrete refutation (avoids 32-bit multiplier bit-blasting
//! on invalid candidates!) and single-circuit incremental carry/no-carry splits.

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use crate::bv::{BvResult, BvSolver};
use crate::ir::{Expr, Op, eval_expr, eval_op};

pub const MASK32: u64 = 0xFFFF_FFFF;

pub const MERGE_OPS: [Op; 10] = [
    Op::Add,
    Op::Sub,
    Op::Mul,
    Op::And,
    Op::Or,
    Op::Xor,
    Op::Min,
    Op::Max,
    Op::SatAdd,
    Op::SatSub,
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Absorber {
    ParamK,
    Lit(u64),
}

#[derive(Debug, Clone)]
pub struct FoldDiscovery {
    pub absorber: Option<Absorber>,
    pub merge: Option<Op>,
    pub elapsed_us: u128,
    pub sat_queries: usize,
    pub concrete_rejections: usize,
}

fn collect_candidates(step: &Expr) -> Vec<Absorber> {
    let mut vars = BTreeSet::new();
    let mut lits = BTreeSet::from([0u64, MASK32]);
    step.vars(&mut vars);
    step.constants(&mut lits);
    let mut out = Vec::new();
    if vars.contains("k") {
        out.push(Absorber::ParamK);
    }
    for c in lits {
        out.push(Absorber::Lit(c & MASK32));
    }
    out
}

fn update_expr(step: &Expr, state: &Expr, item: &Expr) -> Expr {
    // Substitute simultaneously via temporary placeholder so swapping names can't collide.
    let tmp = step.substitute("acc", &Expr::var("__tmp_acc"));
    let tmp = tmp.substitute("elem", item);
    tmp.substitute("__tmp_acc", state)
}

fn fast_refute_absorber(step: &Expr, cand: &Absorber) -> bool {
    let probes: [u64; 8] = [0, 1, 2, 7, 0x7FFF_FFFF, 0x8000_0000, MASK32 - 1, MASK32];
    let mut env = BTreeMap::new();
    for &x in &probes {
        for &k in &[0u64, 1, 27, 100, MASK32] {
            let state = match cand {
                Absorber::ParamK => k,
                Absorber::Lit(c) => *c,
            };
            env.insert("acc".to_string(), state);
            env.insert("elem".to_string(), x);
            env.insert("k".to_string(), k);
            if eval_expr(step, &env, 32) != state {
                return true;
            }
        }
    }
    false
}

fn fast_refute_merge(step: &Expr, op: Op) -> bool {
    // Test both no-carry and carry edge pairs!
    let pairs: [(u64, u64); 10] = [
        (0, 0),
        (1, 1),
        (2, 3),
        (7, 13),
        (100, 250),
        (MASK32, 1),
        (MASK32, MASK32),
        (0x8000_0000, 0x8000_0000),
        (0xFFFF_FFF0, 0x20),
        (0x1234_5678, 0xFEDC_BA98),
    ];
    let states: [u64; 5] = [0, 1, 50, 0x8000_0000, MASK32];
    let ks: [u64; 4] = [0, 1, 27, MASK32];
    let mut env = BTreeMap::new();

    for &(x, y) in &pairs {
        let merged = eval_op(op, x, y, 32);
        for &s in &states {
            for &k in &ks {
                env.insert("k".to_string(), k);
                env.insert("acc".to_string(), s);
                env.insert("elem".to_string(), x);
                let s1 = eval_expr(step, &env, 32);
                env.insert("acc".to_string(), s1);
                env.insert("elem".to_string(), y);
                let lhs = eval_expr(step, &env, 32);

                env.insert("acc".to_string(), s);
                env.insert("elem".to_string(), merged);
                let rhs = eval_expr(step, &env, 32);
                if lhs != rhs {
                    return true;
                }
            }
        }
    }
    false
}

pub fn discover_fold(step: &Expr, verify_drat: bool) -> Result<FoldDiscovery, String> {
    let t0 = Instant::now();
    let stops = collect_candidates(step);
    let mut sat_queries = 0usize;
    let mut concrete_rejections = 0usize;

    // 1. Discover absorber: F(z, elem) == z
    let mut found_absorber = None;
    for cand in stops {
        if fast_refute_absorber(step, &cand) {
            concrete_rejections += 1;
            continue;
        }
        let val_expr = match &cand {
            Absorber::ParamK => Expr::var("k"),
            Absorber::Lit(c) => Expr::lit(*c),
        };
        let lhs = update_expr(step, &val_expr, &Expr::var("elem"));
        let mut solver = BvSolver::new(32);
        if verify_drat {
            solver.enable_proof_logging();
        }
        let l_bv = solver.lower_expr(&lhs);
        let r_bv = solver.lower_expr(&val_expr);
        let bad = solver.bv_ne(&l_bv, &r_bv);
        solver.assert_signal(bad);
        sat_queries += 1;
        if solver.check_assumptions(&[], Some(300_000)) == BvResult::Unsat {
            if verify_drat && bad != crate::aig::Signal::FALSE {
                solver.verify_drat_if_enabled()?;
            }
            found_absorber = Some(cand);
            break;
        }
    }

    // 2. Discover associative block-merge operator G:
    //    F(F(acc, elem), next) == F(acc, G(elem, next))
    let target_expr = update_expr(step, step, &Expr::var("next"));
    let mut found_merge = None;

    for op in MERGE_OPS {
        if fast_refute_merge(step, op) {
            concrete_rejections += 1;
            continue;
        }

        let merged_expr = Expr::bin(op, Expr::var("elem"), Expr::var("next"));
        let rhs_expr = update_expr(step, &Expr::var("acc"), &merged_expr);

        let merge_proved = if crate::ring::ring_equiv(&target_expr, &rhs_expr, 32) {
            true
        } else {
            // Incremental carry / no-carry split on a SINGLE bit-blasted circuit!
            let mut solver = BvSolver::new(32);
            let target_bv = solver.lower_expr(&target_expr);
            let rhs_bv = solver.lower_expr(&rhs_expr);
            if !solver.assert_bv_ne(&target_bv, &rhs_bv) {
                true
            } else {
                let x_bv = solver.var("elem");
                let y_bv = solver.var("next");
                let (_, carry) = solver.bv_add_carry(&x_bv, &y_bv, crate::aig::Signal::FALSE);

                sat_queries += 1;
                if solver.check_assumptions(&[carry], Some(300_000)) != BvResult::Unsat {
                    false
                } else {
                    sat_queries += 1;
                    solver.check_assumptions(&[carry.inv()], Some(300_000)) == BvResult::Unsat
                }
            }
        };
        if !merge_proved {
            continue;
        }

        // Check associativity: G(G(x, y), z) == G(x, G(y, z))
        let assoc_l = Expr::bin(op, merged_expr, Expr::var("last"));
        let assoc_r = Expr::bin(
            op,
            Expr::var("elem"),
            Expr::bin(op, Expr::var("next"), Expr::var("last")),
        );
        if crate::ring::ring_equiv(&assoc_l, &assoc_r, 32) {
            found_merge = Some(op);
            break;
        }
        let mut assoc_solver = BvSolver::new(32);
        if verify_drat {
            assoc_solver.enable_proof_logging();
        }
        let al = assoc_solver.lower_expr(&assoc_l);
        let ar = assoc_solver.lower_expr(&assoc_r);
        if !assoc_solver.assert_bv_ne(&al, &ar) {
            found_merge = Some(op);
            break;
        }
        sat_queries += 1;
        if assoc_solver.check_assumptions(&[], Some(300_000)) == BvResult::Unsat {
            if verify_drat {
                assoc_solver.verify_drat_if_enabled()?;
            }
            found_merge = Some(op);
            break;
        }
    }

    Ok(FoldDiscovery {
        absorber: found_absorber,
        merge: found_merge,
        elapsed_us: t0.elapsed().as_micros(),
        sat_queries,
        concrete_rejections,
    })
}

/// Find a constant slice witness `(acc, k, elem)` where `F(acc, elem) == acc` and `acc != stop`.
pub fn steady_input(step: &Expr, init: Option<u64>, stop: Option<&Absorber>) -> Option<(u64, u64, u64)> {
    let stop = stop?;
    let mut solver = BvSolver::new(32);
    let step_bv = solver.lower_expr(step);
    let acc_bv = solver.var("acc");
    let _k_bv = solver.var("k");
    let _elem_bv = solver.var("elem");
    let stop_bv = match stop {
        Absorber::ParamK => solver.var("k"),
        Absorber::Lit(c) => solver.lower_expr(&Expr::lit(*c)),
    };

    let eq_fix = solver.bv_eq(&step_bv, &acc_bv);
    let ne_stop = solver.bv_ne(&acc_bv, &stop_bv);
    solver.assert_signal(eq_fix);
    solver.assert_signal(ne_stop);

    if let Some(init_val) = init {
        let init_bv = solver.lower_expr(&Expr::lit(init_val));
        let eq_init = solver.bv_eq(&acc_bv, &init_bv);
        solver.assert_signal(eq_init);
    }

    match solver.check_assumptions(&[], Some(200_000)) {
        BvResult::Sat(m) => Some((
            m.get("acc").copied().unwrap_or(0),
            m.get("k").copied().unwrap_or(0),
            m.get("elem").copied().unwrap_or(0),
        )),
        _ => None,
    }
}
