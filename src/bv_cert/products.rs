//! Schedule small distributivity checks on the existing incremental solver.
//! The pattern only chooses assumptions. It never establishes equivalence.

use super::{
    CanonicalCnf, CertNode, Instant, Lit, OP_BADD, OP_BMUL, OP_BNUM, OP_DISTINCT, OP_EQ, OP_NOT,
    OP_SYM, PureBvEvbd, SatSolver, SolveStatus, SymWires, dimacs_to_sat_lit,
};

/// Recognize a * (b + k) versus a*b + a*m. Even when k and m differ the
/// schedule is valid, and the solver must still produce a counterexample.
fn operands(dag: &PureBvEvbd<'_>) -> Option<(u32, u32)> {
    let &[root] = dag.roots.as_slice() else {
        return None;
    };
    let mut cmp = dag.node(root);
    if cmp.op == OP_NOT {
        cmp = dag.node(cmp.arg0 as usize);
        if cmp.op != OP_EQ {
            return None;
        }
    } else if cmp.op != OP_DISTINCT {
        return None;
    }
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
