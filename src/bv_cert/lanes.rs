//! Replay small isomorphic output cones of a word miter. A lane is identified
//! by its entire ordered, signed fanin DAG in local numbering, including all
//! repeated inputs. Even lanes sharing inputs are safe: each template proves
//! a unit from its own Tseitin clauses alone, with no cross-lane assumptions.

use super::{CanonicalCnf, FxMap, GateDef, Instant, LratState, dimacs_to_sat_lit};
use std::collections::hash_map::Entry;

const MAX_NODES: usize = 96;
const MAX_SPLITS: usize = 6;

// Number a cone breadth first. Local wire 1 is the mismatch output.
// The returned map converts a template variable to a canonical variable.
fn shape(cnf: &CanonicalCnf, root: usize) -> Option<(Vec<GateDef>, Vec<usize>)> {
    let mut vars = vec![0, root];
    let mut gates = vec![GateDef::Input];
    while gates.len() < vars.len() {
        if vars.len() > MAX_NODES + 1 {
            return None;
        }
        let gate = cnf.gates[vars[gates.len()]];
        let mut local = |lit: i32| {
            let v = lit.unsigned_abs() as usize;
            let idx = vars.iter().position(|&w| w == v).unwrap_or_else(|| {
                vars.push(v);
                vars.len() - 1
            });
            lit.signum() * idx as i32
        };
        gates.push(match gate {
            GateDef::Input => GateDef::Input,
            GateDef::And(x, y) => GateDef::And(local(x), local(y)),
            GateDef::Xor(x, y) => GateDef::Xor(local(x), local(y)),
            GateDef::Ite(c, t, e) => GateDef::Ite(local(c), local(t), local(e)),
        });
    }
    Some((gates, vars))
}

struct Clause {
    gate: usize,
    offset: u64,
    lits: Vec<i32>,
}

enum Hint {
    Gate(usize, u64),
    Derived(usize),
}

struct Step {
    clause: Vec<i32>,
    hints: Vec<Hint>,
}

// A small failed-literal tree is built only on the first member of each class.
// Every leaf lists exactly the unit propagation prefix up to its first conflict.
fn split(
    clauses: &[Clause],
    order: &[usize],
    block: &mut Vec<i32>,
    steps: &mut Vec<Step>,
) -> Option<usize> {
    let mut values = [0i32; MAX_NODES + 1];
    for &lit in block.iter() {
        values[lit.unsigned_abs() as usize] = -lit;
    }
    let mut hints = Vec::new();
    'propagate: loop {
        let before = hints.len();
        'next: for c in clauses {
            let mut unit = 0;
            for &lit in &c.lits {
                let val = values[lit.unsigned_abs() as usize];
                if val == lit || (val == 0 && unit != 0) {
                    continue 'next;
                }
                if val == 0 {
                    unit = lit;
                }
            }
            hints.push(Hint::Gate(c.gate, c.offset));
            if unit == 0 {
                break 'propagate;
            }
            values[unit.unsigned_abs() as usize] = unit;
        }
        if before == hints.len() {
            if block.len() > MAX_SPLITS {
                return None;
            }
            let &v = order.iter().find(|&&v| values[v] == 0)?;
            block.push(v as i32);
            let left = split(clauses, order, block, steps)?;
            *block.last_mut()? = -(v as i32);
            split(clauses, order, block, steps)?;
            block.pop();
            // The left clause is unit under the parent assumptions. It
            // forces v true, so inline the right child's conflict chain.
            hints = steps.pop()?.hints;
            hints.insert(0, Hint::Derived(left));
            break;
        }
    }
    steps.push(Step {
        clause: block.clone(),
        hints,
    });
    Some(steps.len() - 1)
}

fn compile(gates: &[GateDef]) -> Option<Vec<Step>> {
    let mut clauses = Vec::new();
    let mut uses = vec![0usize; gates.len()];
    let mut inputs = Vec::new();
    for (v, &gate) in gates.iter().enumerate().skip(1) {
        if matches!(gate, GateDef::Input) {
            inputs.push(v);
        }
        let mut offset = 0;
        gate.emit(v as i32, |cl| {
            for &lit in cl {
                uses[lit.unsigned_abs() as usize] += 1;
            }
            clauses.push(Clause {
                gate: v,
                offset,
                lits: cl.to_vec(),
            });
            offset += 1;
        });
    }
    // Shared shuffle selectors and carry inputs are usually the best cuts.
    inputs.sort_by_key(|&v| std::cmp::Reverse(uses[v]));
    let mut steps = Vec::new();
    split(&clauses, &inputs, &mut vec![-1], &mut steps)?;
    Some(steps)
}

fn replay(
    cnf: &CanonicalCnf,
    proof: &mut LratState,
    vars: &[usize],
    steps: &[Step],
) -> Option<u64> {
    let base = proof.next_id;
    let mut hints = Vec::new();
    let mut clause = Vec::new();
    for step in steps {
        clause.clear();
        clause.extend(step.clause.iter().map(|&lit| {
            dimacs_to_sat_lit(lit.signum() * vars[lit.unsigned_abs() as usize] as i32)
        }));
        hints.clear();
        hints.extend(step.hints.iter().map(|hint| match *hint {
            Hint::Gate(v, i) => cnf.first_cid[vars[v]] + i,
            Hint::Derived(i) => base + i as u64,
        }));
        proof.log_add(&clause, &hints);
        if proof.budget_exceeded || proof.body.len() > proof.max_bytes {
            return None;
        }
    }
    Some(proof.next_id - 1)
}

pub(super) fn prove(
    cnf: &CanonicalCnf,
    budget: usize,
    deadline: Option<Instant>,
) -> Option<LratState> {
    let &[root] = cnf.root_lits.as_slice() else {
        return None;
    };
    if root >= 0 || cnf.num_vars > 65_536 {
        return None;
    }
    let (outputs, joins) = cnf.xor_miter(root)?;
    if !(2..=512).contains(&outputs.len()) {
        return None;
    }
    let mut proof = LratState::new(cnf.num_vars as usize, cnf.num_clauses, budget);
    let mut classes = FxMap::default();
    let mut hints = Vec::new();
    for v in outputs {
        if deadline.is_some_and(|d| Instant::now() >= d) {
            return None;
        }
        let (key, vars) = shape(cnf, v)?;
        let count = classes.len();
        let steps = match classes.entry(key) {
            Entry::Occupied(e) => e.into_mut(),
            Entry::Vacant(e) => {
                // Nonuniform carry chains are better left to CDCL.
                if count >= 8 {
                    return None;
                }
                let plan = compile(e.key())?;
                e.insert(plan)
            }
        };
        hints.push(replay(cnf, &mut proof, &vars, steps)?);
    }
    hints.extend(joins.into_iter().map(|v| cnf.first_cid[v] + 2));
    hints.push(cnf.num_clauses);
    proof.log_add(&[], &hints);
    (!proof.budget_exceeded && proof.body.len() <= budget).then_some(proof)
}

#[test]
fn exact_shape_reuses_permutations_but_distinguishes_aliases_and_signs() {
    use GateDef::*;
    let mut cnf = CanonicalCnf {
        dividers: Vec::new(),
        wide_const_rem: false,
        num_vars: 17,
        factors: vec![],
        first_cid: vec![],
        num_clauses: 0,
        sym_wires: vec![],
        probe_vars: vec![],
        root_lits: vec![],
        empty_orig_cid: None,
        gates: vec![
            Input,
            Input,
            Input,
            Input,
            Xor(1, 2),
            Xor(2, 3),
            Xor(3, 4),
            Xor(1, 5),
            Xor(6, 7),
            Input,
            Input,
            Input,
            Xor(9, 10),
            Xor(10, 11),
            Xor(11, 12),
            Xor(9, 13),
            Xor(14, 15),
            And(-8, -16),
        ],
    };
    let (first, a) = shape(&cnf, 8).unwrap();
    let (second, b) = shape(&cnf, 16).unwrap();
    assert_eq!(first, second);
    assert_ne!(a, b);
    assert!(compile(&first).is_some());
    cnf.gates[13] = Xor(9, 11); // same gate types but a different repeated input
    let changed = shape(&cnf, 16).unwrap().0;
    assert_ne!(first, changed);
    assert!(compile(&changed).is_none());
    cnf.gates[13] = And(-10, 11);
    let neg = shape(&cnf, 16).unwrap().0;
    cnf.gates[13] = And(10, 11);
    assert_ne!(neg, shape(&cnf, 16).unwrap().0);
    cnf.gates[17] = And(-8, 8);
    assert!(cnf.xor_miter(-17).is_none());
}
