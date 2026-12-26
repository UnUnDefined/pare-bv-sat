//! Bit-parallel RUP refutations for large circuits with few free input bits.
//!
//! One bit of a u64 represents one node of a binary input decision tree.
//! A node's clause blocks its input prefix, conditional on any gate values
//! inherited from its parent. Leaves close against falsified assertions.
//! An internal node propagates the inherited values its children need, then
//! resolves their clauses on the next input. The root has no inherited gates.

use super::{CanonicalCnf, GateDef, Instant, Lit, LratState, SatSolver};

struct Reason {
    clause: usize,
    output: Lit,
    nodes: u64,
}

fn push_hint(hints: &mut [Vec<u64>], mut nodes: u64, id: u64) {
    while nodes != 0 {
        hints[nodes.trailing_zeros() as usize].push(id);
        nodes &= nodes - 1;
    }
}

/// Move a required propagation to the earliest ancestor that already knows
/// the value. Include its negation in every intervening child clause, so the
/// checker gets that value as an assumption when checking the child.
fn lift(v: usize, mut pending: u64, false_at: &[u64], cuts: &mut [Vec<Lit>]) -> u64 {
    let pos = Lit::pos(v);
    let pos_false = false_at[pos.0 as usize];
    let known = pos_false | false_at[pos.neg().0 as usize];
    if known & ((1 << (cuts.len() / 2)) - 1) == 0 {
        return pending; // No internal node knows this gate.
    }
    let mut local = 0;
    while pending != 0 {
        // Children have larger indices. Both children can request the same
        // parent propagation, so visit them before the parent and deduplicate.
        let node = pending.ilog2() as usize;
        let bit = 1u64 << node;
        pending ^= bit;
        let parent = 1u64 << (node / 2);
        if known & parent != 0 {
            cuts[node].push(if pos_false & bit != 0 { pos } else { pos.neg() });
            pending |= parent;
        } else {
            local |= bit;
        }
    }
    local
}

fn blocking_lit(v: usize, row: usize, bit: usize) -> Lit {
    if row >> bit & 1 == 0 {
        Lit::pos(v)
    } else {
        Lit::neg_var(v)
    }
}

/// Try a complete refutation. Any open leaf, timeout or resource limit
/// leaves CDCL responsible for the result (including SAT model extraction).
pub(super) fn prove(
    sat: &mut SatSolver,
    cnf: &CanonicalCnf,
    clauses: &super::Clauses,
    inputs: &[usize],
    deadline: Option<Instant>,
) -> Option<LratState> {
    debug_assert!((1..=8).contains(&inputs.len()));
    let cases = 1usize << inputs.len();
    let n = cnf.num_vars as usize;
    // Bound speculative time and scratch space, even with a huge byte budget.
    let budget = sat.lrat_state()?.max_bytes;
    if sat.lrat_state()?.budget_exceeded || n.checked_mul(cases.max(64))? > budget.min(1 << 24) {
        return None;
    }

    // After failed-literal probing some primary inputs are fixed. Use their
    // actual level-zero proofs, never just the values in the solver trail.
    let mut fixed = Vec::new();
    for v in 0..n {
        if matches!(cnf.gates[v + 1], GateDef::Input) && !sat.is_unassigned(v) {
            let lit = if sat.model_value(v) {
                Lit::pos(v)
            } else {
                Lit::neg_var(v)
            };
            fixed.push((lit, sat.lrat_ensure_l0_unit(v)));
        }
    }
    // Isolate speculative steps and their byte budget from the CDCL fallback.
    let mut proof = sat.lrat_state()?.clone();
    let leaves = cases.min(32);
    let depth = leaves.ilog2() as usize;
    let mut roots = Vec::with_capacity(cases / leaves);
    let mut reasons = Vec::with_capacity(n);
    let mut false_at = vec![0u64; n * 2];
    let mut needed = vec![0u64; n];
    let mut hints = vec![Vec::new(); 2 * leaves];
    let mut cuts = vec![Vec::new(); 2 * leaves];
    let mut ids = vec![0; 2 * leaves];

    // Heap indices 1..2*leaves, with bit zero reserved for the absent parent.
    let nodes = (u64::MAX >> (64 - 2 * leaves)) & !1;
    for base in (0..cases).step_by(leaves) {
        if deadline.is_some_and(|dl| Instant::now() >= dl) {
            return None;
        }
        false_at.fill(0);
        needed.fill(0);
        reasons.clear();
        for node in 1..2 * leaves {
            cuts[node].clear();
            hints[node].clear();
            let free = depth - node.ilog2() as usize;
            let row = base + (node << free) - leaves;
            for (bit, &v) in inputs.iter().enumerate().skip(free) {
                let lit = blocking_lit(v, row, bit);
                cuts[node].push(lit);
                false_at[lit.0 as usize] |= 1 << node;
            }
        }
        for &(lit, _) in &fixed {
            false_at[lit.neg().0 as usize] = nodes;
        }

        // Canonical Tseitin clauses are grouped by gate in topological order.
        // The output is the newest variable. Record one reason per node when
        // every other literal is false and the output is still unassigned.
        let mut open = nodes & (u64::MAX << leaves);
        for idx in 0..cnf.num_clauses as usize {
            let cl = clauses.clause(idx);
            if let &[root] = cl {
                let mask = open & false_at[root.0 as usize];
                needed[root.var()] |= mask;
                push_hint(&mut hints, mask, idx as u64 + 1);
                open &= !mask;
                continue;
            }
            let out = *cl.iter().max()?;
            let mut mask = nodes & !(false_at[out.0 as usize] | false_at[out.neg().0 as usize]);
            for &lit in cl {
                if lit != out {
                    mask &= false_at[lit.0 as usize];
                }
            }
            if mask != 0 {
                false_at[out.neg().0 as usize] |= mask;
                reasons.push(Reason {
                    clause: idx,
                    output: out,
                    nodes: mask,
                });
            }
        }
        if open != 0 {
            return None;
        }

        // Walk backwards from the leaf conflicts. All consumers of a gate
        // have been processed before its contiguous group of reasons.
        let mut previous = None;
        for r in reasons.iter().rev() {
            let v = r.output.var();
            if previous != Some(v) {
                previous = Some(v);
                needed[v] = lift(v, needed[v], &false_at, &mut cuts);
            }
            let mask = needed[v] & r.nodes;
            if mask != 0 {
                push_hint(&mut hints, mask, r.clause as u64 + 1);
                for &lit in clauses.clause(r.clause) {
                    if lit != r.output {
                        needed[lit.var()] |= mask;
                    }
                }
            }
        }
        for &(lit, id) in &fixed {
            push_hint(&mut hints, needed[lit.var()], id);
        }
        for node in (1..2 * leaves).rev() {
            hints[node].reverse();
            if node < leaves {
                hints[node].extend_from_slice(&ids[node * 2..node * 2 + 2]);
            }
            ids[node] = proof.log_add(&cuts[node], &hints[node]);
        }
        roots.push(ids[1]);
        if proof.budget_exceeded || proof.body.len() > budget {
            return None;
        }
    }

    // Resolve adjacent batch roots on the low remaining bit until empty.
    for start in depth + 1..=inputs.len() {
        for row in 0..roots.len() / 2 {
            let clause: Vec<_> = inputs[start..]
                .iter()
                .enumerate()
                .map(|(bit, &v)| blocking_lit(v, row, bit))
                .collect();
            roots[row] = proof.log_add(&clause, &roots[2 * row..2 * row + 2]);
        }
        roots.truncate(roots.len() / 2);
    }
    (proof.derived_empty && !proof.budget_exceeded && proof.body.len() <= budget).then_some(proof)
}
