//! Bit-parallel RUP refutations for large circuits with few free input bits.
//!
//! One bit of a u64 represents one node of a binary input decision tree.
//! A node's clause blocks its input prefix, conditional on any gate values
//! inherited from its parent. Leaves close against falsified assertions.
//! An internal node propagates the inherited values its children need, then
//! uses one child's clause to force the next input and replays its sibling
//! directly. The root has no inherited gates.

use super::{
    CanonicalCnf, GateDef, Instant, Lit, LratState, SatSolver, compute_active_gate_coi,
    dimacs_to_sat_lit,
};

use crate::lrat::write_uleb128;

// We slice from outputs to inputs, so collect the bytes in reverse too.
// Encode a common clause ID once for all the lanes that need it.
fn push_hint(hints: &mut [Vec<u8>], nodes: u64, id: u64) {
    fn scatter<const N: usize>(hints: &mut [Vec<u8>], mut nodes: u64, bytes: [u8; N]) {
        while nodes != 0 {
            hints[nodes.trailing_zeros() as usize].extend_from_slice(&bytes);
            nodes &= nodes - 1;
        }
    }
    debug_assert_ne!(id, 0);
    let lo = id as u8 | 0x80;
    match id {
        0..=0x7f => scatter(hints, nodes, [id as u8]),
        0x80..=0x3fff => scatter(hints, nodes, [(id >> 7) as u8, lo]),
        0x4000..=0x1f_ffff => {
            scatter(hints, nodes, [(id >> 14) as u8, (id >> 7) as u8 | 0x80, lo])
        }
        _ => {
            let mut mask = nodes;
            while mask != 0 {
                let out = &mut hints[mask.trailing_zeros() as usize];
                let start = out.len();
                write_uleb128(out, id);
                out[start..].reverse();
                mask &= mask - 1;
            }
        }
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
    run(&mut proof, cnf, inputs, &fixed, None, deadline)?;
    proof.derived_empty.then_some(proof)
}

/// Try splitting on a shift overflow wire *before* installing watches. Cut
/// its fanin cone only in the search for a small decision set. Both values
/// still need proofs against the original, unmodified Tseitin clauses.
pub(super) fn prove_shift(
    cnf: &CanonicalCnf,
    budget: usize,
    deadline: Option<Instant>,
) -> Option<LratState> {
    let &probe = cnf.probe_vars.first()?;
    if cnf.num_vars < 4_000 || cnf.sym_wires.len() != 1 || cnf.root_lits.is_empty() {
        return None;
    }
    let n = cnf.num_vars as usize;
    let live = compute_active_gate_coi(cnf, Some(probe + 1), None);
    let inputs: Vec<_> = (0..n)
        .filter(|&v| v != probe && live[v + 1] && matches!(cnf.gates[v + 1], GateDef::Input))
        .take(9)
        .collect();
    // This is a scratch-work estimate, not a lower bound on the
    // resulting bytes. Retain the absolute cap and allow up to the same
    // fourfold headroom as the logger. run() checks the actual bytes.
    if !live[probe + 1]
        || !(1..=8).contains(&inputs.len())
        || n.checked_mul((1usize << inputs.len()).max(64))? > budget.saturating_mul(4).min(1 << 24)
    {
        return None;
    }
    let mut proof = LratState::new(n, cnf.num_clauses, budget);
    // A failed probe gives a RUP unit. Use its ID whenever the other
    // branch needs the shift guard, including when the guard is internal.
    for lit in [Lit::pos(probe), Lit::neg_var(probe)] {
        if let Some(id) = run(&mut proof, cnf, &[], &[], Some(lit), deadline) {
            run(&mut proof, cnf, &inputs, &[(lit, id)], None, deadline)?;
            return proof.derived_empty.then_some(proof);
        }
    }
    None
}

fn run(
    proof: &mut LratState,
    cnf: &CanonicalCnf,
    inputs: &[usize],
    fixed: &[(Lit, u64)],
    blocked: Option<Lit>,
    deadline: Option<Instant>,
) -> Option<u64> {
    // The CDCL path supplies only fixed primary inputs. A direct probe
    // supplies one internal wire, either assumed or justified by a unit.
    let cut = blocked.or_else(|| fixed.first().map(|p| p.0)).map(Lit::var);
    let n = cnf.num_vars as usize;
    let budget = proof.max_bytes;
    let cases = 1usize << inputs.len();
    let leaves = cases.min(32);
    let depth = leaves.ilog2() as usize;
    let mut roots = Vec::with_capacity(cases / leaves);
    let mut false_at = vec![0u64; n * 2];
    let mut needed = vec![0u64; n];
    let mut hints = vec![Vec::new(); 2 * leaves];
    let mut cuts = vec![Vec::new(); 2 * leaves];
    let mut inline = vec![0; 2 * leaves];

    let tables = if inputs.len() == 8
        && fixed.len() == 1
        && matches!(cnf.gates[fixed[0].0.var() + 1], GateDef::And(..))
    {
        super::affine::plan(cnf, proof, deadline)?
    } else {
        Vec::new()
    };

    // Heap indices 1..2*leaves, with bit zero reserved for the absent parent.
    let nodes = (u64::MAX >> (64 - 2 * leaves)) & !1;
    for base in (0..cases).step_by(leaves) {
        if deadline.is_some_and(|dl| Instant::now() >= dl) {
            return None;
        }
        false_at.fill(0);
        needed.fill(0);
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
        if let Some(lit) = blocked {
            debug_assert_eq!(cases, 1);
            cuts[1].push(lit);
            false_at[lit.0 as usize] = nodes;
        }
        for &(lit, _) in fixed {
            false_at[lit.neg().0 as usize] = nodes;
        }

        // A gate used as a cut is already assigned. Never infer a second
        // value or use a reason from its defining clauses at that gate.
        for (v, &gate) in cnf.gates.iter().enumerate().skip(1) {
            let pos = Lit::pos(v - 1);
            let i = pos.0 as usize;
            if matches!(gate, GateDef::Input) || cut == Some(v - 1) {
                continue;
            }
            if let GateDef::Xor(x, y) = gate {
                let a = Lit::pos(x as usize - 1).0 as usize;
                let b = Lit::pos(y as usize - 1).0 as usize;
                let (x0, x1) = (false_at[a], false_at[a + 1]);
                let (y0, y1) = (false_at[b], false_at[b + 1]);
                false_at[i] = (x0 & y0) | (x1 & y1);
                false_at[i + 1] = (x1 & y0) | (x0 & y1);
            } else {
                let mut values = [0; 2];
                reasons(gate, v, nodes, &false_at, |_, out, mask, _, _| {
                    values[usize::from(!out.is_neg())] |= mask;
                });
                false_at[i] = values[0];
                false_at[i + 1] = values[1];
            }
        }

        let mut open = nodes & (u64::MAX << leaves);
        let first_root = cnf.num_clauses - cnf.root_lits.len() as u64 + 1;
        for (idx, &rl) in cnf.root_lits.iter().enumerate() {
            let root = dimacs_to_sat_lit(rl);
            let mask = open & false_at[root.0 as usize];
            needed[root.var()] |= mask;
            push_hint(&mut hints, mask, first_root + idx as u64);
            open &= !mask;
        }
        if open != 0 {
            return None;
        }

        // Slice backwards from the conflicts. An XOR always needs both
        // parents, regardless of the particular original clause selected.
        for v in (1..=n).rev() {
            let gate = cnf.gates[v];
            if needed[v - 1] == 0 || matches!(gate, GateDef::Input) || cut == Some(v - 1) {
                continue;
            }
            let mask = lift(v - 1, needed[v - 1], &false_at, &mut cuts);
            let cid = cnf.first_cid[v];
            if let GateDef::Xor(x, y) = gate {
                if let Some(table) = tables.get(v)
                    && table.first != 0
                {
                    for u in table.inputs {
                        needed[u] |= mask;
                    }
                    table.scatter(&mut hints, mask, &false_at);
                    continue;
                }
                let a = x as usize - 1;
                let b = y as usize - 1;
                needed[a] |= mask;
                needed[b] |= mask;
                let x0 = false_at[a * 2];
                let y0 = false_at[b * 2];
                push_hint(&mut hints, mask & !x0 & !y0, cid);
                push_hint(&mut hints, mask & x0 & y0, cid + 1);
                push_hint(&mut hints, mask & !x0 & y0, cid + 2);
                push_hint(&mut hints, mask & x0 & !y0, cid + 3);
            } else {
                reasons(gate, v, mask, &false_at, |offset, _, active, a, b| {
                    push_hint(&mut hints, active, cid + offset);
                    needed[a] |= active;
                    needed[b] |= active;
                });
            }
        }
        for &(lit, id) in fixed {
            // A unit may be needed in several nodes on the same path. Hoist
            // it just like a gate so an inlined child never repeats a hint.
            let mask = lift(lit.var(), needed[lit.var()], &false_at, &mut cuts);
            push_hint(&mut hints, mask, id);
        }
        for bytes in &mut hints[1..] {
            bytes.reverse();
        }
        // Under the parent's assumptions, the smaller child clause is
        // unit on the split variable. Its sibling can continue the same
        // RUP chain, saving the larger cut and a separate resolution step.
        for node in (1..leaves).rev() {
            let left = 2 * node;
            let right = left + 1;
            let (keep, skip) = if cuts[left].len() <= cuts[right].len() {
                (left, right)
            } else {
                (right, left)
            };
            let id = emit(proof, keep, &cuts, &hints, &inline);
            write_uleb128(&mut hints[node], id);
            inline[node] = skip;
        }
        roots.push(emit(proof, 1, &cuts, &hints, &inline));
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
    (!proof.budget_exceeded && proof.body.len() <= budget).then_some(roots[0])
}

/// A path contains at most six nodes (one 32-leaf batch).
fn emit(
    proof: &mut LratState,
    node: usize,
    cuts: &[Vec<Lit>],
    hints: &[Vec<u8>],
    inline: &[usize],
) -> u64 {
    let path = std::iter::successors(Some(node), |&i| (inline[i] != 0).then_some(inline[i]));
    let bytes = path.clone().map(|i| hints[i].len()).sum();
    proof.log_add_with(&cuts[node], bytes, |out| {
        for i in path {
            out.extend_from_slice(&hints[i]);
        }
    })
}

/// Visit one forcing clause per lane, in canonical order. A binary clause
/// has one prerequisite, represented twice to keep the callback simple.
fn reasons(
    gate: GateDef,
    v: usize,
    mut open: u64,
    false_at: &[u64],
    mut visit: impl FnMut(u64, Lit, u64, usize, usize),
) {
    let mut offset = 0;
    gate.emit(v as i32, |cl| {
        let mut out = Lit::pos(v - 1);
        let mut mask = open;
        let mut a = None;
        let mut b = 0;
        for &l in cl {
            let lit = dimacs_to_sat_lit(l);
            if lit.var() == v - 1 {
                out = lit;
            } else {
                mask &= false_at[lit.0 as usize];
                a.get_or_insert(lit.var());
                b = lit.var();
            }
        }
        if mask != 0 {
            visit(offset, out, mask, a.unwrap(), b);
            open &= !mask;
        }
        offset += 1;
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packed_tree_hints_match_scalar_uleb_at_boundaries() {
        let mut lanes = vec![vec![]; 64];
        let ids = [1, 127, 128, 16_383, 16_384, 2_097_151, 2_097_152, u64::MAX];
        let mut expected = vec![];
        for &id in &ids {
            write_uleb128(&mut expected, id);
        }
        for &id in ids.iter().rev() {
            push_hint(&mut lanes, (1 << 63) | 2, id);
        }
        for (i, bytes) in lanes.iter_mut().enumerate() {
            bytes.reverse();
            if i == 1 || i == 63 {
                assert_eq!(bytes, &expected);
            } else {
                assert!(bytes.is_empty());
            }
        }
    }
}
