//! Local LRAT proofs for reordered three-operand additions. Two ripple
//! stages can have different carry bits. Their *sum* is the same at each
//! column boundary. Prove that invariant from the preceding column before
//! using it, with only the original AND/XOR clauses and ordinary RUP steps.

use super::{CanonicalCnf, GateDef, Instant, Lit, LratState, dimacs_to_sat_lit};

// One bit per signed literal in a single column. Keep both polarities
// adjacent so an odd/even swap gives the complement of a unit.
struct Clause {
    mask: u64,
    id: u64,
}

// Identify the two ripple carries entering each sum. The XOR of each
// side must have the same three data bits. A full adder's carry is the
// complement of the AND joining its negated generate and propagate terms.
fn inputs(
    cnf: &CanonicalCnf,
    v: i32,
    bits: &mut Vec<i32>,
    carries: &mut Vec<i32>,
    depth: usize,
) -> Option<()> {
    if depth > 4 {
        return None;
    }
    match cnf.gates[v as usize] {
        GateDef::Input => bits.push(v),
        GateDef::Xor(a, b) => {
            inputs(cnf, a, bits, carries, depth + 1)?;
            inputs(cnf, b, bits, carries, depth + 1)?;
        }
        GateDef::And(a, b) => {
            let generate =
                |lit: i32| lit < 0 && matches!(cnf.gates[(-lit) as usize], GateDef::And(..));
            carries.push(if generate(a) && generate(b) { -v } else { v });
        }
        _ => return None,
    }
    Some(())
}

struct Column {
    diff: i32,
    bits: Vec<i32>,
    carry: Vec<i32>,
}

fn column(cnf: &CanonicalCnf, diff: i32) -> Option<Column> {
    let GateDef::Xor(x, y) = cnf.gates[diff.abs() as usize] else {
        return None;
    };
    let mut bits = Vec::new();
    let mut other = Vec::new();
    let mut carry = Vec::new();
    inputs(cnf, x, &mut bits, &mut carry, 0)?;
    let n = carry.len();
    inputs(cnf, y, &mut other, &mut carry, 0)?;
    bits.sort_unstable();
    other.sort_unstable();
    if bits.is_empty() && other.is_empty() && n == 1 && carry.len() == 2 {
        // Two isolated majority outputs. Reconstruct both from primary inputs.
        carry.clear();
    } else if bits.len() != 3 || bits != other {
        return None;
    } else {
        match (n, carry.len() - n) {
            (0, 0) | (2, 2) | (2, 1) => {}
            (1, 2) => carry.rotate_left(1),
            _ => return None,
        }
    }
    for (i, x) in carry.iter().enumerate() {
        if carry[..i].iter().any(|y| x.abs() == y.abs()) {
            return None;
        }
    }
    Some(Column { diff, bits, carry })
}

// Each of the two left carries implies at least one right carry. Each
// absent left carry implies at least one absent right carry. Repeating
// with sides exchanged characterizes equality of the two counts.
fn boundary(carry: &[i32]) -> Vec<Vec<i32>> {
    let mut out = Vec::new();
    if let &[a, b, c, d] = carry {
        for (x, y, z) in [(a, c, d), (b, c, d), (c, a, b), (d, a, b)] {
            out.extend([vec![-x, y, z], vec![x, -y, -z]]);
        }
    }
    // At the first shifted carry-save bit, the second addition
    // had no carry-in. Its only incoming wire equals a+b.
    if let &[a, b, c] = carry {
        out.extend([vec![-a, c], vec![-b, c], vec![a, b, -c], vec![-a, -b]]);
    }
    out
}

// Collect one column's gates only. Stop at its incoming carry wires.
fn cone(
    cnf: &CanonicalCnf,
    v: i32,
    stop: &[i32],
    gates: &mut Vec<i32>,
    bits: &mut Vec<i32>,
    depth: usize,
) -> Option<()> {
    let v = v.abs();
    if stop.iter().any(|c| c.abs() == v) || gates.contains(&v) || bits.contains(&v) {
        return Some(());
    }
    if depth > 8 || gates.len() > 28 {
        return None;
    }
    match cnf.gates[v as usize] {
        GateDef::Input => bits.push(v),
        GateDef::Xor(a, b) | GateDef::And(a, b) => {
            cone(cnf, a, stop, gates, bits, depth + 1)?;
            cone(cnf, b, stop, gates, bits, depth + 1)?;
            gates.push(v);
        }
        _ => return None,
    }
    Some(())
}

struct Window<'a> {
    clauses: Vec<Clause>,
    vars: Vec<i32>,
    wires: Vec<i32>,
    proof: &'a mut LratState,
    hints: Vec<u64>,
    reasons: Vec<(u64, u64, u64)>,
}

// A column has at most three operand bits and four incoming carries.
// Check the negated goal against this tiny circuit, splitting a free
// input only if unit propagation by itself doesn't close the case.
impl Window<'_> {
    fn mask(&self, lit: i32) -> Option<u64> {
        let index = self.wires.iter().position(|&v| v == lit.abs())?;
        Some(1u64 << (index * 2 + usize::from(lit < 0)))
    }

    fn add(&mut self, lits: &[i32], id: u64) -> Option<()> {
        let mut mask = 0u64;
        for &lit in lits {
            mask |= self.mask(lit)?;
        }
        self.clauses.push(Clause { mask, id });
        Some(())
    }

    // In a carry-save rewrite the ripple and carry-save forms can
    // share the half adder (x XOR y, x AND y). Prove that its outputs
    // cannot both be true, then split on them instead of x and y.
    fn shared_half_adder(&mut self, cnf: &CanonicalCnf, gates: &[i32]) -> Option<()> {
        let inputs = self.vars.get(..3)?;
        let mut pairs = gates.iter().filter_map(|&v| match cnf.gates[v as usize] {
            GateDef::Xor(x, y) if inputs.contains(&x) && inputs.contains(&y) => Some((v, x, y)),
            _ => None,
        });
        let (Some((p, x, y)), None) = (pairs.next(), pairs.next()) else {
            return Some(());
        };
        let Some(&g) = gates
            .iter()
            .find(|&&v| matches!(cnf.gates[v as usize],GateDef::And(a,b) if (a,b)==(x,y)))
        else {
            return Some(());
        };
        let other = *inputs.iter().find(|&&v| v != x && v != y)?;
        let id = self.derive(&[-p, -g])?;
        self.add(&[-p, -g], id)?;
        self.vars[..3].copy_from_slice(&[p, other, g]);
        Some(())
    }

    fn derive(&mut self, lits: &[i32]) -> Option<u64> {
        let mut assumed = 0;
        for &lit in lits {
            assumed |= self.mask(-lit)?;
        }
        let mut goal = lits.iter().copied().map(dimacs_to_sat_lit).collect();
        self.split(&mut goal, assumed)?;
        self.hints.reverse();
        Some(self.proof.log_add(&goal, &self.hints))
    }

    // Return hints in reverse order. The caller can splice a unit
    // propagation in front without moving or allocating another list.
    fn split(&mut self, goal: &mut Vec<Lit>, assumed: u64) -> Option<()> {
        if self.proof.budget_exceeded || self.proof.body.len() > self.proof.max_bytes {
            return None;
        }
        self.reasons.clear();
        let negate = |mask: u64| {
            ((mask & 0x5555_5555_5555_5555) << 1) | ((mask & 0xaaaa_aaaa_aaaa_aaaa) >> 1)
        };
        let mut truth = assumed;
        let mut falsity = negate(truth);
        loop {
            let before = truth;
            for c in &self.clauses {
                if c.mask & truth != 0 {
                    continue;
                }
                let free = c.mask & !falsity;
                if free == 0 {
                    // Slice this propagation back to the actual conflict.
                    let mut needed = c.mask;
                    self.hints.clear();
                    self.hints.push(c.id);
                    for &(lit, reason, id) in self.reasons.iter().rev() {
                        if needed & lit != 0 {
                            self.hints.push(id);
                            needed |= reason;
                        }
                    }
                    return Some(());
                }
                if free.is_power_of_two() {
                    self.reasons.push((negate(free), c.mask, c.id));
                    truth |= free;
                    falsity |= negate(free);
                }
            }
            if truth == before {
                break;
            }
        }
        for &v in &self.vars {
            let pos = self.mask(v)?;
            if (truth | falsity) & pos != 0 {
                continue;
            }
            let lit = dimacs_to_sat_lit(v);
            goal.push(lit);
            self.split(goal, assumed | negate(pos))?;
            self.hints.reverse();
            let id = self.proof.log_add(goal, &self.hints);
            // Under the negated parent goal this lemma forces the
            // pivot true. Replay the other arm directly after it.
            *goal.last_mut()? = lit.neg();
            self.split(goal, assumed | pos)?;
            goal.pop();
            self.hints.push(id);
            return Some(());
        }
        None
    }
}

pub(super) fn prove(
    cnf: &CanonicalCnf,
    budget: usize,
    deadline: Option<Instant>,
) -> Option<LratState> {
    let &[root] = cnf.root_lits.as_slice() else {
        return None;
    };
    if cnf.sym_wires.len() != 3 || root >= 0 || cnf.num_vars > 32_768 {
        return None;
    }
    // Match the equality miter's AND tree. All signs are retained:
    // XOR hash-consing can move a negation onto the difference wire.
    let mut pending = vec![-root];
    let mut joins = Vec::new();
    let mut cols = Vec::new();
    while let Some(v) = pending.pop() {
        if joins.len() + cols.len() > 512 {
            return None;
        }
        match cnf.gates[v.unsigned_abs() as usize] {
            GateDef::And(a, b) if v > 0 => {
                pending.extend([a, b]);
                joins.push(v as usize);
            }
            GateDef::Xor(..) => cols.push(column(cnf, -v)?),
            _ => return None,
        }
    }
    // bv_eq constructs differences from low to high. Sorting is only
    // a scheduling heuristic. Any missing local proof abandons the
    // entire scratch stream, leaving the regular solver untouched.
    cols.sort_by_key(|c| c.diff.abs());
    if cols
        .windows(2)
        .any(|pair| pair[0].diff.abs() == pair[1].diff.abs())
    {
        return None;
    }
    let mut proof = LratState::new(cnf.num_vars as usize, cnf.num_clauses, budget);
    let mut end = Vec::new();
    let mut incoming: Vec<(Vec<i32>, u64)> = Vec::new();
    // Carry-save forms can share the low sum bit exactly. Its two carry
    // pairs must still be proved from the original low-column gates.
    let mut previous: Option<&Column> = None;
    for next in cols.iter().map(Some).chain([None]) {
        if deadline.is_some_and(|d| Instant::now() >= d) {
            return None;
        }
        let carry = previous.map_or(&[][..], |c| c.carry.as_slice());
        let mut bits = previous.map_or_else(Vec::new, |c| c.bits.clone());
        let mut gates = Vec::new();
        let outgoing = next.map_or(&[][..], |c| c.carry.as_slice());
        for &v in outgoing {
            cone(cnf, v, carry, &mut gates, &mut bits, 0)?;
        }
        if let Some(c) = previous {
            cone(cnf, c.diff, carry, &mut gates, &mut bits, 0)?;
        }
        if bits.len() > 3 || (!carry.is_empty() && bits.len() != 3) {
            return None;
        }
        bits.extend(carry.iter().map(|v| v.abs()));
        if carry.is_empty() && previous.is_some_and(|c| c.bits.is_empty()) {
            // For a standalone majority, branch on the unpaired input first.
            bits.reverse();
        }
        let mut wires = bits.clone();
        wires.extend_from_slice(&gates);
        if wires.len() > 32 {
            return None;
        }
        let mut window = Window {
            clauses: Vec::new(),
            vars: bits,
            wires,
            proof: &mut proof,
            hints: Vec::new(),
            reasons: Vec::new(),
        };
        for (lits, id) in incoming.drain(..) {
            window.add(&lits, id)?;
        }
        for &v in &gates {
            let mut id = cnf.first_cid[v as usize];
            let mut valid = true;
            cnf.gates[v as usize].emit(v, |cl| {
                valid &= window.add(cl, id).is_some();
                id += 1;
            });
            if !valid {
                return None;
            }
        }
        if !carry.is_empty() {
            window.shared_half_adder(cnf, &gates)?;
        }
        if let Some(c) = previous {
            end.push(window.derive(&[-c.diff])?);
        }
        for g in boundary(outgoing) {
            let id = window.derive(&g)?;
            window.add(&g, id)?;
            incoming.push((g, id));
        }
        previous = next;
    }
    // The proved units force every equality join, contradicting
    // the single original root clause. Join IDs are topological.
    joins.sort_unstable();
    joins.dedup();
    for v in joins {
        end.push(cnf.first_cid[v] + 2);
    }
    end.push(cnf.num_clauses);
    proof.log_add(&[], &end);
    (!proof.budget_exceeded && proof.body.len() <= budget).then_some(proof)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bindag::*;
    use crate::bv_cert::{bitblast_pure_bv_evbd, parse_pure_bv_evbd};
    use crate::lrat::DEFAULT_CERT_MAX_BYTES;

    #[test]
    fn direct_window_proof_respects_bytes_time_and_polarity() {
        let mut b = EvbdBuilder::new();
        let x = b.sym_bv("x", 16);
        let y = b.sym_bv("y", 16);
        let z = b.sym_bv("z", 16);
        let xy = b.binary(OP_BADD, SORT_BV, 16, x, y);
        let xz = b.binary(OP_BADD, SORT_BV, 16, x, z);
        let lhs = b.binary(OP_BADD, SORT_BV, 16, xy, z);
        let rhs = b.binary(OP_BADD, SORT_BV, 16, xz, y);
        let bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, rhs);
        let flip = b.bv_u64(1 << 15, 16);
        let wrong = b.binary(OP_BXOR, SORT_BV, 16, rhs, flip);
        let mutant = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, wrong);
        let blast = |root| {
            let slab = b.finish(&[root]);
            let dag = parse_pure_bv_evbd(&slab).ok().unwrap();
            bitblast_pure_bv_evbd(&dag, None, None).unwrap().unwrap()
        };
        let cnf = blast(bad);
        let proof = prove(&cnf, DEFAULT_CERT_MAX_BYTES, None).expect("expected column proof");
        let size = proof.body.len();
        assert!(proof.derived_empty);
        assert!(prove(&cnf, size, None).is_some());
        assert!(prove(&cnf, size - 1, None).is_none());
        assert!(prove(&cnf, size, Some(Instant::now())).is_none());
        assert!(prove(&blast(mutant), DEFAULT_CERT_MAX_BYTES, None).is_none());
    }
}
