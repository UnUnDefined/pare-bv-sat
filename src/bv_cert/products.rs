//! Schedule arithmetic checks on the existing incremental solver.
//! Patterns only guide search. Only a global proof establishes equivalence.

use super::{
    CanonicalCnf, CertNode, CertifiedFraigStats, Instant, Lit, OP_BADD, OP_BMUL, OP_BNUM,
    OP_DISTINCT, OP_EQ, OP_NOT, OP_SYM, ProveClauseOutcome, PureBvEvbd, SatSolver, SolveStatus,
    SymWires, Val, Wire, collect_cert_local_cone, dimacs_to_sat_lit, prove_equivalence,
};

fn comparison(dag: &PureBvEvbd<'_>) -> Option<CertNode> {
    let &[root] = dag.roots.as_slice() else {
        return None;
    };
    let mut cmp = dag.node(root);
    if cmp.op == OP_NOT && cmp.arity_raw == 1 {
        cmp = dag.node(cmp.arg0 as usize);
        if cmp.op != OP_EQ {
            return None;
        }
    } else if cmp.op != OP_DISTINCT {
        return None;
    }
    (cmp.arity_raw == 2).then_some(cmp)
}

/// Recognize a * (b + k) versus a*b + a*m. Even when k and m differ the
/// schedule is valid, and the solver must still produce a counterexample.
fn operands(dag: &PureBvEvbd<'_>) -> Option<(u32, u32)> {
    let cmp = comparison(dag)?;
    let binary = |n: CertNode| {
        (n.arity_raw == 2).then(|| (dag.node(n.arg0 as usize), dag.node(n.arg1 as usize)))
    };
    let (mut product, mut sum) = binary(cmp)?;
    if sum.op == OP_BMUL {
        std::mem::swap(&mut product, &mut sum);
    }
    if product.op != OP_BMUL || sum.op != OP_BADD || !(7..=10).contains(&product.width) {
        return None;
    }
    let (a, offset) = binary(product)?;
    if a.op != OP_SYM || offset.op != OP_BADD {
        return None;
    }
    let (mut b, mut k) = binary(offset)?;
    if b.op == OP_BNUM {
        std::mem::swap(&mut b, &mut k);
    }
    if b.op != OP_SYM || k.op != OP_BNUM || a.arg0 == b.arg0 {
        return None;
    }
    let factor = |term: CertNode| {
        let (x, y) = binary(term)?;
        (term.op == OP_BMUL && x.op == OP_SYM && x.arg0 == a.arg0).then_some(y)
    };
    let (left, right) = binary(sum)?;
    let (mut x, mut y) = (factor(left)?, factor(right)?);
    if x.op == OP_BNUM {
        std::mem::swap(&mut x, &mut y);
    }
    (x.op == OP_SYM && x.arg0 == b.arg0 && y.op == OP_BNUM).then_some((a.arg0, b.arg0))
}

pub(super) fn schedule(
    sat: &mut SatSolver,
    dag: &PureBvEvbd<'_>,
    cnf: &CanonicalCnf,
    deadline: Option<Instant>,
) -> Option<SolveStatus> {
    if cnf.sym_wires.len() != 2 {
        return None;
    }
    let (a, b) = operands(dag)?;
    let word = |id: u32| {
        let name = dag.symbols[id as usize];
        let (_, SymWires::Bv(bits)) = cnf.sym_wires.iter().find(|(s, _)| s == name)? else {
            return None;
        };
        Some(bits)
    };
    let (a, b) = (word(a)?, word(b)?);
    // Fix the common multiplicand and the low bits of the multiplier.
    // Leave four high bits free. At most 16 bits enter the case schedule.
    let mut order = Vec::with_capacity(16);
    for &bit in a.iter().chain(&b[..b.len().checked_sub(4)?]) {
        let lit = dimacs_to_sat_lit(bit?);
        if sat.is_eliminated(lit.var()) {
            return None;
        }
        order.push(lit);
    }
    cases(sat, &order, deadline)
}

fn cases(sat: &mut SatSolver, order: &[Lit], deadline: Option<Instant>) -> Option<SolveStatus> {
    if order.len() > 16 {
        return None;
    }
    let mut assumptions = vec![Lit::pos(0); order.len()];
    for row in 0..(1usize << order.len()) {
        for (i, &lit) in order.iter().rev().enumerate() {
            assumptions[order.len() - 1 - i] = if row & (1 << i) == 0 { lit } else { lit.neg() };
        }
        match sat.solve_with_assumptions_deadline(&assumptions, None, deadline) {
            SolveStatus::Sat => return Some(SolveStatus::Sat),
            SolveStatus::Unknown => return Some(SolveStatus::Unknown),
            SolveStatus::Unsat => {}
        }
        if sat
            .lrat_state()
            .is_some_and(|p| p.derived_empty || p.budget_exceeded)
        {
            break;
        }
    }
    // A failed assumption closes only that case. Require an unconditional
    // solve with the same learned clauses and LRAT stream for global UNSAT.
    Some(sat.solve_with_assumptions_deadline(&[], None, deadline))
}

/// A shared constant factor makes the two multiplicands useful candidates
/// for equivalence. The bits are only hints. Even unequal inputs can produce
/// equal products, e.g. when the factor is even.
pub(super) fn factors(dag: &PureBvEvbd<'_>, vals: &[Option<Val>]) -> Vec<(Lit, Lit)> {
    if comparison(dag).is_none() {
        return Vec::new();
    }
    let mut products = Vec::new();
    for i in (0..dag.num_nodes).rev() {
        let n = dag.node(i);
        if n.op != OP_BMUL || n.arity_raw != 2 || vals[i].is_none() || !(16..=64).contains(&n.width)
        {
            continue;
        }
        let (mut x, mut k) = (n.arg0, n.arg1);
        if dag.node(x as usize).op == OP_BNUM {
            std::mem::swap(&mut x, &mut k);
        }
        if dag.node(k as usize).op != OP_BNUM {
            continue;
        }
        for &(factor, y) in &products {
            if factor == k && x != y {
                let word = |id: u32| vals[id as usize].as_ref().unwrap().as_bv();
                return word(x)
                    .iter()
                    .zip(word(y))
                    .filter_map(|(&a, &b)| match (a, b) {
                        (Wire::Lit(a), Wire::Lit(b)) if a != b => {
                            Some((dimacs_to_sat_lit(a), dimacs_to_sat_lit(b)))
                        }
                        _ => None,
                    })
                    .collect();
            }
        }
        products.push((k, x));
        if products.len() == 8 {
            break;
        }
    }
    Vec::new()
}

/// Prove both directions before moving to the next bit. Keep all derived
/// clauses in the current proof, even if a later probe runs out of budget.
pub(super) fn probe_factors(
    sat: &mut SatSolver,
    cnf: &CanonicalCnf,
    deadline: Option<Instant>,
    stats: &mut CertifiedFraigStats,
) -> SolveStatus {
    let mut queue = Vec::new();
    let mut vars = Vec::new();
    let start = sat.stats.conflicts;
    for &(a, b) in &cnf.factors {
        if sat.stats.conflicts - start >= 12_000
            || sat.lrat_state().is_some_and(|p| p.budget_exceeded)
        {
            break;
        }
        collect_cert_local_cone(
            &cnf.gates,
            &[a.var() + 1, b.var() + 1],
            32,
            &mut queue,
            &mut vars,
        );
        sat.focus_vars(&vars);
        match prove_equivalence(sat, a, b, 512, deadline, stats) {
            ProveClauseOutcome::GlobalUnsat => return SolveStatus::Unsat,
            ProveClauseOutcome::GlobalSat => return SolveStatus::Sat,
            ProveClauseOutcome::Unknown => break,
            ProveClauseOutcome::AlreadyImplied | ProveClauseOutcome::Proved => {}
        }
    }
    SolveStatus::Unknown
}

/// Reuse the same CDCL database and LRAT stream across input partitions.
/// Split the first byte and two more bits, keeping the case count at most 1024.
pub(super) fn partition(
    sat: &mut SatSolver,
    cnf: &CanonicalCnf,
    deadline: Option<Instant>,
) -> Option<SolveStatus> {
    if cnf.factors.is_empty()
        || !(2..=3).contains(&cnf.sym_wires.len())
        || !cnf
            .sym_wires
            .iter()
            .all(|(_, s)| matches!(s, SymWires::Bv(bits) if bits.len() == 8))
    {
        return None;
    }
    let inputs = super::collect_unassigned_inputs(sat, &cnf.sym_wires, 24)?;
    let order: Vec<_> = inputs.into_iter().take(10).map(Lit::pos).collect();
    cases(sat, &order, deadline)
}
