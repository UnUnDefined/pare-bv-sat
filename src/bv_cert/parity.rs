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

impl Fact {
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
        let bits = [idx >> 1, idx & 1, 1 ^ (idx >> 1) ^ (idx & 1)];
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
        let step = plan(cnf, &sig, g)?;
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
