//! Pare proof-guided bit-vector superoptimizer and incremental abductive guard synthesizer.
//!
//! Direct Rust counterpart to `tools/pare_superopt.py`, accelerated by:
//! - Native Rust concrete probe evaluation & CEGIS enumeration
//! - Single-circuit incremental CDCL assumption solving for 32-step interval abduction
//! - Counterexample-guided interval jumping (`lo = k_bad + 1` / `hi = k_bad - 1`)
//! - Optional independent DRAT/RUP proof certification on every UNSAT theorem

use std::collections::{BTreeSet, HashMap, HashSet};
use std::time::Instant;

use crate::bv::{BvResult, BvSolver, prove_equiv};
use crate::ir::{Expr, Guard, Op, eval_op, eval_u32_dsk};

pub const MASK32: u64 = 0xFFFF_FFFF;

pub const DEFAULT_PROBES: [(u32, u32, u32); 16] = [
    (0, 0, 0),
    (1, 1, 1),
    (0xFFFF_FFFF, 0xFFFF_FFFF, 0xFFFF_FFFF),
    (0, 0xFFFF_FFFF, 0),
    (0xFFFF_FFFF, 0, 0xFFFF_FFFF),
    (7, 13, 5),
    (13, 7, 1),
    (0x8000_0000, 0x7FFF_FFFF, 3),
    (0xFFFF_FFF0, 0x0000_0020, 0xFFFF_FFF8),
    (0x1234_5678, 0x9ABC_DEF0, 0x00FF_00FF),
    (0xDEAD_BEEF, 0xCAFE_BABE, 16),
    (42, 42, 0xFFFF_FFFF),
    (100, 250, 150),
    (250, 100, 50),
    (0x0001_0000, 0x0001_0000, 2),
    (3, 9, 0xAAAA_5555),
];

#[derive(Debug, Clone)]
pub struct AbducedGuard {
    pub name: String,
    pub guard: Guard,
    pub expr: Expr,
    pub effect: &'static str,
    pub cost: (u32, usize, usize),
    pub proof_time_us: u128,
}

#[derive(Debug, Clone)]
pub struct SuperoptResult {
    pub original: Expr,
    pub original_cost: (u32, usize, usize),
    pub best: Expr,
    pub best_cost: (u32, usize, usize),
    pub best_effect: &'static str,
    pub improved: bool,
    pub guards: Vec<AbducedGuard>,
    pub cegis_counterexamples: Vec<(u32, u32, u32)>,
    pub search_time_us: u128,
}

fn is_not(node: &Expr) -> Option<&Expr> {
    if let Expr::Bin(Op::Xor, a, b) = node {
        if **b == Expr::Lit(MASK32) {
            return Some(a);
        }
        if **a == Expr::Lit(MASK32) {
            return Some(b);
        }
    }
    None
}

/// Memory-aware AVX2 cost model matching `tools/pare_superopt.py::expr_cost`.
pub fn expr_cost(expr: &Expr) -> (u32, usize, usize) {
    if matches!(expr, Expr::Var(v) if v == "dst") {
        return (0, 0, 1);
    }
    let mut used = BTreeSet::new();
    expr.vars(&mut used);
    let uses_dst = used.contains("dst");
    let uses_src = used.contains("src");
    if !uses_dst && !uses_src {
        let is_atom = matches!(expr, Expr::Lit(_)) || matches!(expr, Expr::Var(v) if v == "k");
        let sz = expr.size();
        return (2 + if is_atom { 0 } else { 2 }, sz / 2, sz);
    }

    let base: u32 = if !uses_dst {
        8
    } else if uses_src {
        24
    } else {
        18
    };

    let mut seen: HashSet<&Expr> = HashSet::new();
    let mut alu_cost = 0u32;
    let mut op_count = 0usize;

    fn walk<'a>(
        node: &'a Expr,
        seen: &mut HashSet<&'a Expr>,
        alu_cost: &mut u32,
        op_count: &mut usize,
    ) {
        if !matches!(node, Expr::Bin(_, _, _)) || !seen.insert(node) {
            return;
        }
        if let Expr::Bin(op, a, b) = node {
            *op_count += 1;
            if *op == Op::And {
                if let Some(inner_b) = is_not(b) {
                    walk(a, seen, alu_cost, op_count);
                    walk(inner_b, seen, alu_cost, op_count);
                    *alu_cost += 1;
                    return;
                }
                if let Some(inner_a) = is_not(a) {
                    walk(inner_a, seen, alu_cost, op_count);
                    walk(b, seen, alu_cost, op_count);
                    *alu_cost += 1;
                    return;
                }
            }
            walk(a, seen, alu_cost, op_count);
            walk(b, seen, alu_cost, op_count);
            *alu_cost += match op {
                Op::Mul | Op::SatAdd => 4,
                Op::SatSub => 2,
                _ => 1,
            };
        }
    }

    walk(expr, &mut seen, &mut alu_cost, &mut op_count);
    (base + alu_cost, op_count, expr.size())
}

pub fn classify_effect(expr: &Expr) -> &'static str {
    if matches!(expr, Expr::Var(v) if v == "dst") {
        return "noop";
    }
    if matches!(expr, Expr::Var(v) if v == "src") {
        return "copy_src";
    }
    let mut used = BTreeSet::new();
    expr.vars(&mut used);
    if !used.contains("dst") && !used.contains("src") {
        return "fill";
    }
    if !used.contains("dst") {
        return "write_only";
    }
    "read_modify_write"
}

fn fingerprint(expr: &Expr, probes: &[(u32, u32, u32)]) -> Vec<u32> {
    probes
        .iter()
        .map(|&(d, s, k)| eval_u32_dsk(expr, d, s, k))
        .collect()
}

fn rewrite_once(node: &Expr) -> Vec<Expr> {
    let Expr::Bin(op, a_box, b_box) = node else {
        return Vec::new();
    };
    let a = a_box.as_ref();
    let b = b_box.as_ref();
    let mut out = Vec::new();

    if let (Expr::Lit(ca), Expr::Lit(cb)) = (a, b) {
        out.push(Expr::Lit(eval_op(*op, *ca, *cb, 32)));
    }
    if op.is_commutative() && a != b {
        out.push(Expr::bin(*op, b.clone(), a.clone()));
    }

    match op {
        Op::Add => {
            if *a == Expr::Lit(0) {
                out.push(b.clone());
            }
            if *b == Expr::Lit(0) {
                out.push(a.clone());
            }
            if a == b {
                out.push(Expr::bin(Op::Shl, a.clone(), Expr::Lit(1)));
            }
            for (lhs, rhs) in [(a, b), (b, a)] {
                if let (Expr::Bin(Op::Min, mx, my), Expr::Bin(Op::SatSub, sx, sy)) = (lhs, rhs) {
                    if (sx == mx && sy == my) || (sx == my && sy == mx) {
                        out.push(sx.as_ref().clone());
                    }
                }
            }
            if let (Expr::Bin(Op::Mul, a1, a2), Expr::Bin(Op::Mul, b1, b2)) = (a, b) {
                for (ax, ac) in [(a1, a2), (a2, a1)] {
                    for (bx, bc) in [(b1, b2), (b2, b1)] {
                        if ac == bc {
                            out.push(Expr::bin(
                                Op::Mul,
                                Expr::bin(Op::Add, ax.as_ref().clone(), bx.as_ref().clone()),
                                ac.as_ref().clone(),
                            ));
                        }
                    }
                }
            }
            if let Expr::Bin(Op::Sub, a1, a2) = a {
                if a2.as_ref() == b {
                    out.push(a1.as_ref().clone());
                }
            }
            if let Expr::Bin(Op::Sub, b1, b2) = b {
                if b2.as_ref() == a {
                    out.push(b1.as_ref().clone());
                }
            }
            if let (Expr::Bin(Op::Add, a1, a2), Expr::Lit(cb)) = (a, b) {
                if let Expr::Lit(ca2) = a2.as_ref() {
                    out.push(Expr::bin(
                        Op::Add,
                        a1.as_ref().clone(),
                        Expr::Lit((ca2.wrapping_add(*cb)) & MASK32),
                    ));
                }
            }
        }
        Op::Sub => {
            if *b == Expr::Lit(0) {
                out.push(a.clone());
            }
            if a == b {
                out.push(Expr::Lit(0));
            }
            if let Expr::Bin(Op::Add, a1, a2) = a {
                if a1.as_ref() == b {
                    out.push(a2.as_ref().clone());
                }
                if a2.as_ref() == b {
                    out.push(a1.as_ref().clone());
                }
            }
        }
        Op::Mul => {
            if *a == Expr::Lit(0) || *b == Expr::Lit(0) {
                out.push(Expr::Lit(0));
            }
            if *a == Expr::Lit(1) {
                out.push(b.clone());
            }
            if *b == Expr::Lit(1) {
                out.push(a.clone());
            }
            if let Expr::Lit(c) = *b {
                if c > 0 && c.is_power_of_two() {
                    out.push(Expr::bin(Op::Shl, a.clone(), Expr::Lit(c.trailing_zeros() as u64)));
                }
            }
            if let Expr::Lit(c) = *a {
                if c > 0 && c.is_power_of_two() {
                    out.push(Expr::bin(Op::Shl, b.clone(), Expr::Lit(c.trailing_zeros() as u64)));
                }
            }
        }
        Op::SatAdd => {
            if *a == Expr::Lit(0) {
                out.push(b.clone());
            }
            if *b == Expr::Lit(0) {
                out.push(a.clone());
            }
            if *a == Expr::Lit(MASK32) || *b == Expr::Lit(MASK32) {
                out.push(Expr::Lit(MASK32));
            }
            for (lhs, rhs) in [(a, b), (b, a)] {
                if let Expr::Bin(Op::SatSub, r1, r2) = rhs {
                    if r2.as_ref() == lhs {
                        out.push(Expr::bin(Op::Max, lhs.clone(), r1.as_ref().clone()));
                    }
                }
                if let (Expr::Bin(Op::Min, mx, my), Expr::Bin(Op::SatSub, sx, sy)) = (lhs, rhs) {
                    if (sx == mx && sy == my) || (sx == my && sy == mx) {
                        out.push(sx.as_ref().clone());
                    }
                }
            }
        }
        Op::SatSub => {
            if *b == Expr::Lit(0) {
                out.push(a.clone());
            }
            if *a == Expr::Lit(0) || a == b || *b == Expr::Lit(MASK32) {
                out.push(Expr::Lit(0));
            }
            if let Expr::Bin(Op::SatSub, b1, b2) = b {
                if b1.as_ref() == a {
                    out.push(Expr::bin(Op::Min, a.clone(), b2.as_ref().clone()));
                }
            }
            if let (Expr::Bin(Op::Max, a1, a2), Expr::Bin(Op::Min, b1, b2)) = (a, b) {
                if (a1 == b1 && a2 == b2) || (a1 == b2 && a2 == b1) {
                    out.push(Expr::bin(Op::Sub, a.clone(), b.clone()));
                }
            }
            if let Expr::Bin(Op::Max, a1, a2) = a {
                if a2.as_ref() == b {
                    out.push(Expr::bin(Op::SatSub, a1.as_ref().clone(), b.clone()));
                }
                if a1.as_ref() == b {
                    out.push(Expr::bin(Op::SatSub, a2.as_ref().clone(), b.clone()));
                }
            }
            if let Expr::Bin(Op::Min, b1, b2) = b {
                if b1.as_ref() == a {
                    out.push(Expr::bin(Op::SatSub, a.clone(), b2.as_ref().clone()));
                }
                if b2.as_ref() == a {
                    out.push(Expr::bin(Op::SatSub, a.clone(), b1.as_ref().clone()));
                }
            }
        }
        Op::Min => {
            if a == b || *a == Expr::Lit(MASK32) {
                out.push(b.clone());
            }
            if *b == Expr::Lit(MASK32) {
                out.push(a.clone());
            }
            if *a == Expr::Lit(0) || *b == Expr::Lit(0) {
                out.push(Expr::Lit(0));
            }
            for (lhs, rhs) in [(a, b), (b, a)] {
                if let Expr::Bin(Op::Max, l1, l2) = lhs {
                    if l1.as_ref() == rhs || l2.as_ref() == rhs {
                        out.push(rhs.clone());
                    }
                }
                if let Expr::Bin(Op::Min, l1, l2) = lhs {
                    if l1.as_ref() == rhs || l2.as_ref() == rhs {
                        out.push(lhs.clone());
                    }
                }
            }
        }
        Op::Max => {
            if a == b || *a == Expr::Lit(0) {
                out.push(b.clone());
            }
            if *b == Expr::Lit(0) {
                out.push(a.clone());
            }
            if *a == Expr::Lit(MASK32) || *b == Expr::Lit(MASK32) {
                out.push(Expr::Lit(MASK32));
            }
            for (lhs, rhs) in [(a, b), (b, a)] {
                if let Expr::Bin(Op::Min, l1, l2) = lhs {
                    if l1.as_ref() == rhs || l2.as_ref() == rhs {
                        out.push(rhs.clone());
                    }
                }
                if let Expr::Bin(Op::Max, l1, l2) = lhs {
                    if l1.as_ref() == rhs || l2.as_ref() == rhs {
                        out.push(lhs.clone());
                    }
                }
            }
        }
        Op::And => {
            if *a == Expr::Lit(0) || *b == Expr::Lit(0) {
                out.push(Expr::Lit(0));
            }
            if *a == Expr::Lit(MASK32) || a == b {
                out.push(b.clone());
            }
            if *b == Expr::Lit(MASK32) {
                out.push(a.clone());
            }
            if is_not(a) == Some(b) || is_not(b) == Some(a) {
                out.push(Expr::Lit(0));
            }
            for (lhs, rhs) in [(a, b), (b, a)] {
                if let Expr::Bin(Op::Or, r1, r2) = rhs {
                    if r1.as_ref() == lhs || r2.as_ref() == lhs {
                        out.push(lhs.clone());
                    }
                }
            }
        }
        Op::Or => {
            if *a == Expr::Lit(0) || a == b {
                out.push(b.clone());
            }
            if *b == Expr::Lit(0) {
                out.push(a.clone());
            }
            if *a == Expr::Lit(MASK32) || *b == Expr::Lit(MASK32) {
                out.push(Expr::Lit(MASK32));
            }
            if is_not(a) == Some(b) || is_not(b) == Some(a) {
                out.push(Expr::Lit(MASK32));
            }
            for (lhs, rhs) in [(a, b), (b, a)] {
                if let Expr::Bin(Op::And, r1, r2) = rhs {
                    if r1.as_ref() == lhs || r2.as_ref() == lhs {
                        out.push(lhs.clone());
                    }
                }
                if let (Expr::Bin(Op::And, la, lb), Expr::Bin(Op::And, ra, rb)) = (lhs, rhs) {
                    for (l1, l2) in [(la.as_ref(), lb.as_ref()), (lb.as_ref(), la.as_ref())] {
                        if let Some(m) = is_not(l2) {
                            if rb.as_ref() == m {
                                out.push(Expr::bin(
                                    Op::Xor,
                                    l1.clone(),
                                    Expr::bin(
                                        Op::And,
                                        Expr::bin(Op::Xor, l1.clone(), ra.as_ref().clone()),
                                        m.clone(),
                                    ),
                                ));
                            } else if ra.as_ref() == m {
                                out.push(Expr::bin(
                                    Op::Xor,
                                    l1.clone(),
                                    Expr::bin(
                                        Op::And,
                                        Expr::bin(Op::Xor, l1.clone(), rb.as_ref().clone()),
                                        m.clone(),
                                    ),
                                ));
                            }
                        }
                    }
                }
            }
        }
        Op::Xor => {
            if *a == Expr::Lit(0) {
                out.push(b.clone());
            }
            if *b == Expr::Lit(0) {
                out.push(a.clone());
            }
            if a == b {
                out.push(Expr::Lit(0));
            }
            for (lhs, rhs) in [(a, b), (b, a)] {
                if let Expr::Bin(Op::Xor, l1, l2) = lhs {
                    if l1.as_ref() == rhs {
                        out.push(l2.as_ref().clone());
                    }
                    if l2.as_ref() == rhs {
                        out.push(l1.as_ref().clone());
                    }
                }
            }
        }
        Op::Shl | Op::Shr => {
            if *b == Expr::Lit(0) {
                out.push(a.clone());
            }
            if *a == Expr::Lit(0) {
                out.push(Expr::Lit(0));
            }
            if let (Expr::Bin(inner_op, a1, a2), Expr::Lit(cb)) = (a, b) {
                if inner_op == op {
                    if let Expr::Lit(ca2) = a2.as_ref() {
                        let total = ca2 + cb;
                        if total >= 32 {
                            out.push(Expr::Lit(0));
                        } else {
                            out.push(Expr::bin(*op, a1.as_ref().clone(), Expr::Lit(total)));
                        }
                    }
                }
            }
        }
        Op::Eq | Op::Uge | Op::UDiv | Op::URem | Op::Ashr | Op::Slt => {}
    }

    out
}

fn expand_node(node: &Expr) -> Vec<Expr> {
    let mut results = rewrite_once(node);
    if let Expr::Bin(op, a, b) = node {
        for a2 in rewrite_once(a) {
            results.push(Expr::bin(*op, a2, b.as_ref().clone()));
        }
        for b2 in rewrite_once(b) {
            results.push(Expr::bin(*op, a.as_ref().clone(), b2));
        }
        if matches!(a.as_ref(), Expr::Bin(_, _, _)) {
            for a2 in expand_node(a).into_iter().take(12) {
                results.push(Expr::bin(*op, a2, b.as_ref().clone()));
            }
        }
        if matches!(b.as_ref(), Expr::Bin(_, _, _)) {
            for b2 in expand_node(b).into_iter().take(12) {
                results.push(Expr::bin(*op, a.as_ref().clone(), b2));
            }
        }
    }
    results
}

pub fn saturate_rewrites(root: &Expr, max_nodes: usize, max_iters: usize) -> Vec<Expr> {
    let mut seen: HashSet<Expr> = HashSet::new();
    seen.insert(root.clone());
    let mut frontier = vec![root.clone()];
    let size_limit = (root.size() + 4).max(13);

    for _ in 0..max_iters {
        if frontier.is_empty() || seen.len() >= max_nodes {
            break;
        }
        frontier.sort_by_key(expr_cost);
        let mut nxt = Vec::new();
        for node in frontier.iter().take(40) {
            for cand in expand_node(node) {
                if cand.size() <= size_limit && seen.insert(cand.clone()) {
                    nxt.push(cand);
                    if seen.len() >= max_nodes {
                        break;
                    }
                }
            }
            if seen.len() >= max_nodes {
                break;
            }
        }
        frontier = nxt;
    }

    let mut all: Vec<Expr> = seen.into_iter().collect();
    all.sort_by_key(expr_cost);
    all
}

fn collect_subexprs(e: &Expr, out: &mut Vec<Expr>) {
    out.push(e.clone());
    if let Expr::Bin(_, a, b) = e {
        collect_subexprs(a, out);
        collect_subexprs(b, out);
    }
}

fn cegis_enumerate(
    root: &Expr,
    roles: &[&str],
    probes: &[(u32, u32, u32)],
    max_level: usize,
) -> Vec<Expr> {
    let target_fp = fingerprint(root, probes);
    let orig_cost = expr_cost(root);

    let mut consts = BTreeSet::from([0u64, 1u64, MASK32]);
    root.constants(&mut consts);
    let mut subs = Vec::new();
    collect_subexprs(root, &mut subs);

    let mut by_fp: HashMap<Vec<u32>, Expr> = HashMap::new();
    let mut matches: Vec<Expr> = Vec::new();

    fn add_cand(
        cand: Expr,
        orig_cost: (u32, usize, usize),
        probes: &[(u32, u32, u32)],
        target_fp: &[u32],
        by_fp: &mut HashMap<Vec<u32>, Expr>,
        matches: &mut Vec<Expr>,
    ) {
        let c = expr_cost(&cand);
        if c >= orig_cost {
            return;
        }
        let fp = fingerprint(&cand, probes);
        if fp == target_fp {
            matches.push(cand.clone());
        }
        match by_fp.get(&fp) {
            Some(prev) if expr_cost(prev) <= c => {}
            _ => {
                by_fp.insert(fp, cand);
            }
        }
    }

    for &r in roles {
        if matches!(r, "dst" | "src" | "k") {
            add_cand(Expr::var(r), orig_cost, probes, &target_fp, &mut by_fp, &mut matches);
        }
    }
    for &c in &consts {
        add_cand(Expr::lit(c), orig_cost, probes, &target_fp, &mut by_fp, &mut matches);
    }
    for s in subs {
        if expr_cost(&s) < orig_cost {
            add_cand(s, orig_cost, probes, &target_fp, &mut by_fp, &mut matches);
        }
    }

    let bin_ops = [
        Op::Add,
        Op::Sub,
        Op::And,
        Op::Or,
        Op::Xor,
        Op::Min,
        Op::Max,
        Op::SatAdd,
        Op::SatSub,
        Op::Mul,
    ];
    let mut shift_amts: Vec<u64> = consts.iter().copied().filter(|&c| c > 0 && c < 32).collect();
    if !shift_amts.contains(&1) {
        shift_amts.push(1);
    }

    for _level in 0..max_level {
        let mut pool: Vec<Expr> = by_fp.values().cloned().collect();
        pool.sort_by_key(expr_cost);
        pool.truncate(32);

        for (i, a) in pool.iter().enumerate() {
            for &sh in &shift_amts {
                add_cand(
                    Expr::bin(Op::Shl, a.clone(), Expr::lit(sh)),
                    orig_cost,
                    probes,
                    &target_fp,
                    &mut by_fp,
                    &mut matches,
                );
                add_cand(
                    Expr::bin(Op::Shr, a.clone(), Expr::lit(sh)),
                    orig_cost,
                    probes,
                    &target_fp,
                    &mut by_fp,
                    &mut matches,
                );
            }
            for (j, b) in pool.iter().enumerate() {
                for &op in &bin_ops {
                    if op.is_commutative() && j < i {
                        continue;
                    }
                    add_cand(
                        Expr::bin(op, a.clone(), b.clone()),
                        orig_cost,
                        probes,
                        &target_fp,
                        &mut by_fp,
                        &mut matches,
                    );
                }
            }
        }
        if !matches.is_empty() {
            break;
        }
    }

    matches.sort_by_key(expr_cost);
    matches.dedup();
    matches
}

/// Incremental 32-bit interval abduction:
/// Bit-blasts `orig != target` ONCE into a single `BvSolver` and reuses learned clauses
/// across all binary search steps, jumping directly past SAT counterexamples!
fn find_interval_bound_incremental(
    orig: &Expr,
    target: &Expr,
    is_ge: bool,
    start_k: u64,
) -> u64 {
    let mut solver = BvSolver::new(32);
    let o_bv = solver.lower_expr(orig);
    let c_bv = solver.lower_expr(target);
    if !solver.assert_bv_ne(&o_bv, &c_bv) {
        return if is_ge { 0 } else { MASK32 };
    }

    if is_ge {
        let mut lo = 0u64;
        let mut hi = start_k;
        let mut best = start_k;
        while lo <= hi {
            let mid = lo + (hi - lo) / 2;
            let guard_sig = solver.lower_guard(&Guard::Ge(mid));
            match solver.check_assumptions(&[guard_sig], Some(200_000)) {
                BvResult::Unsat => {
                    best = mid;
                    if mid == 0 {
                        break;
                    }
                    hi = mid - 1;
                }
                BvResult::Sat(model) => {
                    // Counterexample jump: any v <= k_bad is also falsified by k_bad!
                    let k_bad = model.get("k").copied().unwrap_or(mid);
                    let jump = k_bad.max(mid);
                    if jump >= MASK32 {
                        break;
                    }
                    lo = jump + 1;
                }
                BvResult::Unknown => {
                    if mid >= MASK32 {
                        break;
                    }
                    lo = mid + 1;
                }
            }
        }
        best
    } else {
        let mut lo = start_k;
        let mut hi = MASK32;
        let mut best = start_k;
        while lo <= hi {
            let mid = lo + (hi - lo) / 2;
            let guard_sig = solver.lower_guard(&Guard::Le(mid));
            match solver.check_assumptions(&[guard_sig], Some(200_000)) {
                BvResult::Unsat => {
                    best = mid;
                    if mid >= MASK32 {
                        break;
                    }
                    lo = mid + 1;
                }
                BvResult::Sat(model) => {
                    let k_bad = model.get("k").copied().unwrap_or(mid);
                    let jump = k_bad.min(mid);
                    if jump == 0 {
                        break;
                    }
                    hi = jump - 1;
                }
                BvResult::Unknown => {
                    if mid == 0 {
                        break;
                    }
                    hi = mid - 1;
                }
            }
        }
        best
    }
}

fn replace_mul_k(node: &Expr) -> (Expr, bool) {
    match node {
        Expr::Bin(Op::Mul, a, b) => {
            let (a2, ca) = replace_mul_k(a);
            let (b2, cb) = replace_mul_k(b);
            if matches!(&b2, Expr::Var(v) if v == "k") {
                return (Expr::bin(Op::Shl, a2, Expr::var("k_shift")), true);
            }
            if matches!(&a2, Expr::Var(v) if v == "k") {
                return (Expr::bin(Op::Shl, b2, Expr::var("k_shift")), true);
            }
            (Expr::bin(Op::Mul, a2, b2), ca || cb)
        }
        Expr::Bin(op, a, b) => {
            let (a2, ca) = replace_mul_k(a);
            let (b2, cb) = replace_mul_k(b);
            (Expr::bin(*op, a2, b2), ca || cb)
        }
        _ => (node.clone(), false),
    }
}

fn abduce_collapse_guards(
    orig: &Expr,
    general_best: &Expr,
    roles: &[&str],
    verify_drat: bool,
) -> Result<Vec<AbducedGuard>, String> {
    if !roles.contains(&"k") {
        return Ok(Vec::new());
    }
    let mut guards = Vec::new();
    let base_cost = expr_cost(general_best);
    let mut seen: HashSet<(String, String)> = HashSet::new();

    let mut try_record = |name: String, guard_spec: Guard, cand_expr: Expr| -> Result<(), String> {
        let cand_canon = cand_expr.canonicalize();
        let key = (format!("{guard_spec:?}"), cand_canon.to_sexpr());
        if seen.contains(&key) {
            return Ok(());
        }
        let t0 = Instant::now();
        let res = prove_equiv(orig, &cand_canon, &guard_spec, 32, verify_drat)?;
        let elapsed_us = t0.elapsed().as_micros();
        if res == BvResult::Unsat {
            seen.insert(key);
            let is_pow2 = matches!(guard_spec, Guard::Pow2);
            let effect = if is_pow2 {
                "strength_reduced"
            } else {
                classify_effect(&cand_canon)
            };
            let cost = if is_pow2 {
                (base_cost.0.saturating_sub(3).max(1), base_cost.1, base_cost.2)
            } else {
                expr_cost(&cand_canon)
            };
            guards.push(AbducedGuard {
                name,
                guard: guard_spec,
                expr: cand_canon,
                effect,
                cost,
                proof_time_us: elapsed_us,
            });
        }
        Ok(())
    };

    for (label, kval) in [("k_zero", 0u64), ("k_one", 1u64), ("k_all_ones", MASK32)] {
        let specialized = general_best.substitute("k", &Expr::lit(kval));
        let cands = saturate_rewrites(&specialized, 120, 6);
        let best_pt = &cands[0];
        if expr_cost(best_pt) < base_cost {
            let eff = classify_effect(best_pt);
            let (gname, gspec) = if kval == MASK32 && matches!(eff, "noop" | "fill" | "copy_src") {
                let lo = find_interval_bound_incremental(orig, best_pt, true, MASK32);
                if lo < MASK32 {
                    (format!("k_ge_{lo:#x}"), Guard::Ge(lo))
                } else {
                    (label.to_string(), Guard::Eq(kval))
                }
            } else if kval == 0 && matches!(eff, "noop" | "fill" | "copy_src") {
                let hi = find_interval_bound_incremental(orig, best_pt, false, 0);
                if hi > 0 {
                    (format!("k_le_{hi:#x}"), Guard::Le(hi))
                } else {
                    (label.to_string(), Guard::Eq(kval))
                }
            } else {
                (label.to_string(), Guard::Eq(kval))
            };
            try_record(gname, gspec, best_pt.clone())?;
        }
    }

    let (pow2_expr, changed) = replace_mul_k(general_best);
    if changed {
        try_record("k_pow2".to_string(), Guard::Pow2, pow2_expr)?;
    }

    guards.sort_by(|a, b| a.cost.0.cmp(&b.cost.0).then_with(|| a.name.cmp(&b.name)));
    Ok(guards)
}

pub fn superoptimize(
    orig: &Expr,
    roles: &[&str],
    cegis_rounds: usize,
    verify_drat: bool,
) -> Result<SuperoptResult, String> {
    let t0 = Instant::now();
    let orig_cost = expr_cost(orig);
    let mut probes: Vec<(u32, u32, u32)> = DEFAULT_PROBES.to_vec();
    let mut counterexamples = Vec::new();

    let mut best = orig.clone();
    let mut best_cost = orig_cost;

    let sat_cands = saturate_rewrites(orig, 250, 8);
    for cand in sat_cands {
        let c_cost = expr_cost(&cand);
        if c_cost >= best_cost {
            break;
        }
        if fingerprint(&cand, &probes) != fingerprint(orig, &probes) {
            continue;
        }
        match prove_equiv(orig, &cand, &Guard::Always, 32, verify_drat)? {
            BvResult::Unsat => {
                best = cand;
                best_cost = c_cost;
                break;
            }
            BvResult::Sat(m) => {
                let cex = (
                    m.get("dst").copied().unwrap_or(0) as u32,
                    m.get("src").copied().unwrap_or(0) as u32,
                    m.get("k").copied().unwrap_or(0) as u32,
                );
                counterexamples.push(cex);
                probes.push(cex);
            }
            BvResult::Unknown => {}
        }
    }

    for _ in 0..cegis_rounds {
        let enum_cands = cegis_enumerate(&best, roles, &probes, 2);
        let mut improved = false;
        let mut rejected = false;
        for cand in enum_cands {
            let c_cost = expr_cost(&cand);
            if c_cost >= best_cost {
                break;
            }
            match prove_equiv(orig, &cand, &Guard::Always, 32, verify_drat)? {
                BvResult::Unsat => {
                    best = cand;
                    best_cost = c_cost;
                    improved = true;
                    break;
                }
                BvResult::Sat(m) => {
                    let cex = (
                        m.get("dst").copied().unwrap_or(0) as u32,
                        m.get("src").copied().unwrap_or(0) as u32,
                        m.get("k").copied().unwrap_or(0) as u32,
                    );
                    counterexamples.push(cex);
                    probes.push(cex);
                    rejected = true;
                    break;
                }
                BvResult::Unknown => {}
            }
        }
        if !improved && !rejected {
            break;
        }
    }

    let best = best.canonicalize();
    let final_ok = prove_equiv(orig, &best, &Guard::Always, 32, verify_drat)?;
    if final_ok != BvResult::Unsat {
        return Err("final best candidate failed equivalence proof".to_string());
    }

    let guards = abduce_collapse_guards(orig, &best, roles, verify_drat)?;

    Ok(SuperoptResult {
        original: orig.clone(),
        original_cost: orig_cost,
        best_effect: classify_effect(&best),
        improved: best_cost < orig_cost,
        best,
        best_cost,
        guards,
        cegis_counterexamples: counterexamples,
        search_time_us: t0.elapsed().as_micros(),
    })
}
