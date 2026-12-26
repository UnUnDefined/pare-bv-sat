//! Close XOR miters by proving small even-parity relations. An equation is
//! just a compact index to two or four ordinary CNF clauses. Every use in
//! the proof names the particular unit/conflicting clause, never an XOR rule.

use super::{CanonicalCnf, FxMap, GateDef, Instant, Lit, LratState, splitmix64};

// A leading zero stands for false. Variables are sorted so the two sides
// of a shared equality reuse the same proof.
type Goal = [usize; 3];

fn goal(a: usize, b: usize, c: usize) -> Goal {
    let mut g = [a, b, c];
    g.sort_unstable();
    g
}

#[derive(Clone, Copy)]
struct Fact {
    vars: Goal,
    // ID forbidding each odd assignment, indexed by the first two bits.
    ids: [u64; 4],
}

fn odd_assignment(idx: usize) -> [usize; 3] {
    [idx >> 1, idx & 1, 1 ^ (idx >> 1) ^ (idx & 1)]
}

impl Fact {
    fn clause(&self, idx: usize) -> [Lit; 3] {
        let bits = odd_assignment(idx);
        std::array::from_fn(|j| blocking(self.vars[j], bits[j]))
    }

    fn gate(cnf: &CanonicalCnf, v: usize) -> Option<Self> {
        let GateDef::Xor(a, b) = cnf.gates[v] else {
            return None;
        };
        let id = cnf.first_cid[v];
        Some(Self {
            vars: [a as usize, b as usize, v],
            ids: [id + 1, id + 3, id + 2, id],
        })
    }
}

struct Step {
    gates: [usize; 2],
    needs: [Goal; 2],
    pivot: usize,
}

const NONE: Goal = [0; 3];

// To prove x ^ y ^ t = 0, match x = a ^ b with y = c ^ d and
// prove a = c and b ^ d ^ t = 0. A reassociation can leave one extra
// term t to carry down a chain until it cancels.
fn plan(cnf: &CanonicalCnf, sig: &[u64], g: Goal) -> Option<Step> {
    if g[1] == 0 {
        let [a, b, _] = Fact::gate(cnf, g[2])?.vars;
        return Some(Step {
            gates: [g[2], 0],
            needs: [goal(0, a, b), NONE],
            pivot: a,
        });
    }
    for i in 0..3 {
        let Some(f) = Fact::gate(cnf, g[i]) else {
            continue;
        };
        let [a, b, x] = f.vars;
        for (u, v) in [(a, b), (b, a)] {
            if g.contains(&u) {
                let t = g.into_iter().find(|&z| z != x && z != u)?;
                let need = if v == t { NONE } else { goal(0, v, t) };
                return Some(Step {
                    gates: [x, 0],
                    needs: [need, NONE],
                    pivot: 0,
                });
            }
        }
    }
    for (i, j, k) in [(0, 1, 2), (0, 2, 1), (1, 2, 0)] {
        let Some(f) = Fact::gate(cnf, g[i]) else {
            continue;
        };
        let Some(h) = Fact::gate(cnf, g[j]) else {
            continue;
        };
        let [p, q, x] = f.vars;
        let [r, s, y] = h.vars;
        for (a, b) in [(p, q), (q, p)] {
            for (c, d) in [(r, s), (s, r)] {
                if sig[a] != sig[c] {
                    continue;
                }
                let first = if a == c { NONE } else { goal(0, a, c) };
                let second = if b == d {
                    goal(0, 0, g[k])
                } else {
                    goal(b, d, g[k])
                };
                return Some(Step {
                    gates: [x, y],
                    needs: [first, second],
                    pivot: a,
                });
            }
        }
    }
    if g[0] != 0 {
        return None;
    }
    let [a, b, x] = Fact::gate(cnf, g[2])?.vars;
    Some(Step {
        gates: [x, 0],
        needs: [goal(a, b, g[1]), NONE],
        pivot: a,
    })
}

fn blocking(v: usize, bit: usize) -> Lit {
    if bit == 0 {
        Lit::pos(v - 1)
    } else {
        Lit::neg_var(v - 1)
    }
}

/// Values 0,1 are Boolean, 2 is unassigned. Try only the few clauses of
/// this step. A simulation collision or a non-unit derivation simply fails.
fn propagate(facts: &[Fact], values: &mut [usize], hints: &mut Vec<u64>) -> Option<()> {
    loop {
        let start = hints.len();
        for f in facts {
            let [a, b, c] = f.vars;
            let [x, y, z] = [values[a], values[b], values[c]];
            let (u, w, idx) = match (x, y, z) {
                (2, 0..=1, 0..=1) => (a, y ^ z, ((1 ^ y ^ z) << 1) | y),
                (0..=1, 2, 0..=1) => (b, x ^ z, (x << 1) | (1 ^ x ^ z)),
                (0..=1, 0..=1, 2) => (c, x ^ y, (x << 1) | y),
                (0..=1, 0..=1, 0..=1) if x ^ y ^ z == 1 => {
                    hints.push(f.ids[(x << 1) | y]);
                    return Some(());
                }
                _ => continue,
            };
            values[u] = w;
            hints.push(f.ids[idx]);
        }
        if hints.len() == start {
            return None;
        }
    }
}

fn derive(
    proof: &mut LratState,
    g: Goal,
    facts: &[Fact],
    pivot: usize,
    values: &mut [usize],
    hints: &mut Vec<u64>,
) -> Option<Fact> {
    if (g[0] != 0 && g[0] == g[1]) || g[1] == g[2] || (pivot != 0 && g.contains(&pivot)) {
        return None;
    }
    let mut result = Fact {
        vars: g,
        ids: [0; 4],
    };
    let terms = &g[g.partition_point(|&v| v == 0)..];
    let mut clause = [Lit(0); 4];
    for idx in 0usize..1 << (terms.len() - 1) {
        let bits = odd_assignment(idx);
        for (out, (&v, &bit)) in clause
            .iter_mut()
            .zip(terms.iter().zip(&bits[3 - terms.len()..]))
        {
            *out = blocking(v, bit);
        }
        // Prove C v pivot, then use it to force pivot under !C and close
        // the other branch. No unproved assumption survives in C.
        let mut id = 0;
        for branch in usize::from(pivot == 0)..=1 {
            for f in facts {
                for v in f.vars {
                    values[v] = 2;
                }
            }
            for (&v, bit) in g.iter().zip(bits) {
                values[v] = bit;
            }
            values[0] = 0;
            hints.clear();
            if pivot != 0 {
                values[pivot] = branch;
                if branch == 0 {
                    clause[terms.len()] = blocking(pivot, 0);
                } else {
                    hints.push(id);
                }
            }
            propagate(facts, values, hints)?;
            id = proof.log_add(&clause[..terms.len() + 1 - branch], hints);
        }
        result.ids[idx] = id;
    }
    Some(result)
}

/// A true decoder output fixes its entire positive AND cone, often including
/// all the shift decisions. Replay those binary clauses backwards, then the
/// gates forwards. Only a conflict with the asserted root licenses !selector.
fn exclude_selector(
    cnf: &CanonicalCnf,
    selector: usize,
    values: &mut [i8],
    hints: &mut Vec<u64>,
) -> Option<()> {
    values.fill(0);
    hints.clear();
    values[selector] = 1;
    for v in (1..=selector).rev() {
        if values[v] == 1 && let GateDef::And(x, y) = cnf.gates[v] {
            for (offset, lit) in [(0, x), (1, y)] {
                let slot = &mut values[lit.unsigned_abs() as usize];
                let val = lit.signum() as i8;
                if *slot == val {
                    continue;
                }
                hints.push(cnf.first_cid[v] + offset);
                if *slot == -val {
                    return Some(());
                }
                *slot = val;
            }
        }
    }
    for (v, &gate) in cnf.gates.iter().enumerate().skip(1) {
        if values[v] != 0 {
            continue;
        }
        let read = |lit: i32| values[lit.unsigned_abs() as usize] * lit.signum() as i8;
        let (val, offset) = match gate {
            GateDef::And(x, y) => match (read(x), read(y)) {
                (-1, _) => (-1, 0),
                (_, -1) => (-1, 1),
                (1, 1) => (1, 2),
                _ => continue,
            },
            GateDef::Xor(x, y) => match (values[x as usize], values[y as usize]) {
                (1, 1) => (-1, 0),
                (-1, -1) => (-1, 1),
                (1, -1) => (1, 2),
                (-1, 1) => (1, 3),
                _ => continue,
            },
            _ => continue,
        };
        values[v] = val;
        hints.push(cnf.first_cid[v] + offset);
    }
    if values[(-cnf.root_lits[0]) as usize] != 1 {
        return None;
    }
    hints.push(cnf.num_clauses);
    Some(())
}

/// When two long congruent tails have a small, differently associated
/// prefix, rule out just the selectors feeding that prefix. Its XORs then
/// collapse to proved zero units, regardless of the other input decisions.
/// No assumption of one-hotness or of fingerprint uniqueness is required.
fn zero_prefix(
    cnf: &CanonicalCnf,
    proof: &mut LratState,
    goal: Goal,
    deadline: Option<Instant>,
) -> Option<Vec<u64>> {
    let n = cnf.num_vars as usize;
    let mut needed = vec![false; n + 1];
    for v in goal {
        needed[v] = true;
    }
    let mut selectors = Vec::new();
    for v in (1..=goal[2]).rev() {
        if needed[v] {
            match cnf.gates[v] {
                GateDef::Xor(x, y) => {
                    needed[x as usize] = true;
                    needed[y as usize] = true;
                }
                GateDef::And(..) if selectors.len() < 64 => selectors.push(v),
                _ => return None,
            }
        }
    }
    // Leave large or dense cones to the bit-parallel tree.
    if n * selectors.len() > (1 << 22).min(proof.max_bytes.saturating_mul(2)) {
        return None;
    }
    let mut ids = vec![0; n + 1];
    let mut values = vec![0; n + 1];
    let mut hints = Vec::with_capacity(n);
    for v in selectors {
        if proof.budget_exceeded || proof.body.len() > proof.max_bytes
            || deadline.is_some_and(|dl| Instant::now() >= dl)
        {
            return None;
        }
        exclude_selector(cnf, v, &mut values, &mut hints)?;
        ids[v] = proof.log_add(&[Lit::neg_var(v - 1)], &hints);
    }
    for (v, &gate) in cnf.gates.iter().enumerate().skip(1) {
        if let GateDef::Xor(x, y) = gate {
            let (a, b) = (ids[x as usize], ids[y as usize]);
            if a != 0 && b != 0 {
                ids[v] = proof.log_add(&[Lit::neg_var(v - 1)], &[a, b, cnf.first_cid[v] + 1]);
            }
        }
    }
    Some(ids)
}

pub(super) fn prove(
    cnf: &CanonicalCnf,
    budget: usize,
    deadline: Option<Instant>,
) -> Option<LratState> {
    let &[root] = cnf.root_lits.as_slice() else {
        return None;
    };
    let n = cnf.num_vars as usize;
    // Bound speculation on large miters selected for the shift path.
    if root >= 0 || !(4_000..=65_536).contains(&n) || cnf.probe_vars.is_empty() {
        return None;
    }
    // Treat non-XOR gates as independent symbols. Fingerprints only
    // guide matching. They never justify any derived clause.
    let mut seed = 0;
    let mut sig = vec![0u64; n + 1];
    for v in 1..=n {
        sig[v] = match cnf.gates[v] {
            GateDef::Xor(x, y) => sig[x as usize] ^ sig[y as usize],
            _ => splitmix64(&mut seed),
        };
    }
    // A negative AND tree asserting that at least one XOR differs.
    let mut pending = vec![-root];
    let mut seen = vec![0; n + 1];
    let mut joins = Vec::new();
    let mut goals = Vec::new();
    while let Some(lit) = pending.pop() {
        let v = lit.unsigned_abs() as usize;
        if seen[v] == lit {
            continue;
        }
        seen[v] = lit;
        match cnf.gates[v] {
            GateDef::And(a, b) if lit > 0 => {
                pending.extend([a, b]);
                joins.push(v);
            }
            GateDef::Xor(..) if lit < 0 && sig[v] == 0 => goals.push([0, 0, v]),
            _ => return None,
        }
    }
    let mut proof = LratState::new(n, cnf.num_clauses, budget);
    let mut done: FxMap<Goal, Fact> = FxMap::default();
    // Explicit postorder avoids recursion on deep chains. Each subgoal
    // replaces at least one output by strictly earlier gate inputs.
    let mut stack = goals.clone();
    let mut values = vec![2; n + 1];
    let mut hints = Vec::with_capacity(5);
    let mut facts = Vec::with_capacity(4);
    let mut zero = None;
    let mut visits = 0;
    while let Some(&g) = stack.last() {
        visits += 1;
        if done.contains_key(&g) {
            stack.pop();
            continue;
        }
        if proof.budget_exceeded
            || proof.body.len() > budget
            || visits > 8 * n
            || (visits % 256 == 0 && deadline.is_some_and(|dl| Instant::now() >= dl))
        {
            return None;
        }
        let step = plan(cnf, &sig, g);
        if step.is_none() && zero.is_none() {
            zero = Some(zero_prefix(cnf, &mut proof, g, deadline)?);
        }
        if let Some(ids) = &zero
            && g.iter().all(|&v| v == 0 || ids[v] != 0)
        {
            facts.clear();
            for v in g.into_iter().filter(|&v| v != 0) {
                facts.push(Fact { vars: [0, 0, v], ids: [ids[v], 0, 0, 0] });
            }
            done.insert(g, derive(&mut proof, g, &facts, 0, &mut values, &mut hints)?);
            stack.pop();
            continue;
        }
        let step = step?;
        facts.clear();
        for v in step.gates {
            if v != 0 {
                facts.push(Fact::gate(cnf, v)?);
            }
        }
        let mut ready = true;
        for child in step.needs {
            if child == NONE {
                continue;
            }
            if let Some(f) = done.get(&child) {
                facts.push(*f);
            } else {
                stack.push(child);
                ready = false;
            }
        }
        if ready {
            done.insert(
                g,
                derive(&mut proof, g, &facts, step.pivot, &mut values, &mut hints)?,
            );
            stack.pop();
        }
    }
    hints.clear();
    for g in goals {
        hints.push(done[&g].ids[0]);
    }
    joins.sort_unstable();
    for v in joins {
        hints.push(cnf.first_cid[v] + 2);
    }
    hints.push(cnf.num_clauses);
    proof.log_add(&[], &hints);
    (!proof.budget_exceeded && proof.body.len() <= budget).then_some(proof)
}

/// Lift XOR through a tree of muxes with common selectors. Only the
/// outermost relations are attached to CDCL. Inner clauses are just RUP
/// lemmas and ordinary backward trimming removes any unused ones.
/// Return the number of relations attached, or Err for level-zero UNSAT.
pub(super) fn lift_muxes(
    sat: &mut super::SatSolver,
    cnf: &CanonicalCnf,
    deadline: Option<Instant>,
) -> Result<usize, ()> {
    let n = cnf.gates.len();
    // Limit this speculative pass to mux-heavy circuits. Each match adds
    // eight short clauses before slicing.
    if n > 32_768
        || cnf
            .gates
            .iter()
            .filter(|g| matches!(g, GateDef::Ite(..)))
            .count()
            < n / 4
    {
        return Ok(0);
    }
    let mut muxes = FxMap::default();
    for (v, &g) in cnf.gates.iter().enumerate() {
        if let GateDef::Ite(c, t, e) = g {
            if e > 0 {
                muxes.insert((c, t as usize, e as usize), v);
            }
        }
    }
    let active = super::compute_active_gate_coi(cnf, None, Some(sat));
    let mut facts = vec![None; n];
    let mut used = vec![false; n];
    let mut targets = vec![];
    for (v, &g) in cnf.gates.iter().enumerate() {
        if v % 256 == 0 && deadline.is_some_and(|dl| Instant::now() >= dl) {
            break;
        }
        if let GateDef::Xor(..) = g {
            facts[v] = Fact::gate(cnf, v);
            continue;
        }
        let GateDef::Ite(c, t, e) = g else { continue };
        if e < 0 || !active[v] {
            continue;
        }
        let (Some(hi), Some(mut lo)) = (facts[t as usize], facts[e as usize]) else {
            continue;
        };
        // Inner relations can disappear completely during trimming. Allow
        // three budgets of speculative recording, leaving the fourth
        // for CDCL. finish_cert still enforces the exact wire limit.
        if sat.lrat_state().is_none_or(|p| {
            p.budget_exceeded || p.body.len().saturating_add(256) > p.max_bytes.saturating_mul(3)
        }) {
            break;
        }
        // Both orientations matter because mk_xor sorts its two inputs.
        for _ in 0..2 {
            if let (Some(&a), Some(&b)) = (
                muxes.get(&(c, hi.vars[0], lo.vars[0])),
                muxes.get(&(c, hi.vars[1], lo.vars[1])),
            ) {
                let vars = [a, b, v];
                // The three selected inputs must still be unassigned when
                // the checker assumes the three outputs and the selector.
                if vars
                    .iter()
                    .any(|&z| hi.vars.contains(&z) || lo.vars.contains(&z))
                {
                    break;
                }
                let mut fact = Fact { vars, ids: [0; 4] };
                for i in 0..4 {
                    let bits = odd_assignment(i);
                    let [x, y, z] = fact.clause(i);
                    // With the selector false each output forces its else
                    // input. Their odd parity contradicts the child fact.
                    // The resulting clause forces the selector true for
                    // the second branch, which uses the then inputs.
                    let [p, q, r] =
                        std::array::from_fn(|j| cnf.first_cid[vars[j]] + bits[j] as u64);
                    let arm = sat.log_rup(
                        &[x, y, z, Lit::pos(c as usize - 1)],
                        &[p + 2, q + 2, r + 2, lo.ids[i]],
                    );
                    fact.ids[i] = sat.log_rup(&[x, y, z], &[arm, p, q, r, hi.ids[i]]);
                }
                facts[v] = Some(fact);
                used[t as usize] = true;
                used[e as usize] = true;
                targets.push(v);
                break;
            }
            lo.vars.swap(0, 1);
            lo.ids.swap(1, 2);
        }
    }
    let mut focus = Vec::new();
    for v in targets {
        if used[v] {
            continue;
        }
        let f = facts[v].unwrap();
        for i in 0..4 {
            // Reference the existing derived ID, including for any
            // simplification by the solver's level-zero unit proofs.
            if !sat.add_orig_clause_lrat(f.ids[i], &f.clause(i)) {
                return Err(());
            }
        }
        focus.extend(f.vars.map(|v| v - 1));
    }
    sat.focus_vars(&focus);
    Ok(focus.len() / 3)
}
