//! McMillan interpolation over the actual CDCL LRAT trace. The trace is
//! internal evidence only. The two public refutations use ordinary EVBD.
use super::*;
use crate::aig::{Circuit, TseitinLowerer};
use crate::lrat;

fn unknown(reason: &str) -> Stop {
    Stop::Unknown(reason.into())
}

pub(super) fn interpolate(
    p: &mut ProofSession,
    decls: &str,
    a: &str,
    b: &str,
    shared: &[String],
) -> Proof<Report> {
    if parse_commands(decls)?
        .iter()
        .any(|n| n.as_list().and_then(|l| l.first()).and_then(Sexp::sym) == Some("assert"))
    {
        return Err("decls_smt2 cannot contain assertions".to_string().into());
    }
    let a = expression(a)?;
    let b = expression(b)?;
    let left = p.formula(&a)?;
    let right = p.formula(&b)?;
    pure(p)?;
    let ctx = &p.sess.ctx;
    let c = &ctx.solver.circuit;
    let mut allowed = HashMap::new();
    for name in shared {
        let sym = abduction::symbol(name)?;
        let Some((_, v)) = ctx.declared.iter().find(|(n, _)| n == name) else {
            return Err(format!("undeclared shared variable '{name}'").into());
        };
        match v {
            TermVal::Bool(s) => {
                allowed.insert(s.node(), sym);
            }
            TermVal::Bv(bv) => {
                for (i, s) in bv.bits.iter().enumerate() {
                    allowed.insert(s.node(), format!("(= ((_ extract {i} {i}) {sym}) #b1)"));
                }
            }
            TermVal::Array(_) => return Err("array in shared_vars".to_string().into()),
        }
    }

    // Record unsimplified originals, including all units, in two partitions.
    // No local Tseitin name or false sentinel crosses the boundary.
    p.remaining()?;
    let mut recorder = SatSolver::new();
    recorder.enable_proof_logging();
    let mut a_map = TseitinLowerer::new(&mut recorder);
    let root = a_map.lower(c, &mut recorder, left);
    recorder.add_unit(root);
    let (mut clauses, _) = recorder.take_proof().unwrap();
    let boundary = clauses.len();
    let first_b = recorder.num_vars();
    recorder.enable_proof_logging();
    let mut b_map = TseitinLowerer::partition(c, &mut recorder, &a_map);
    let root = b_map.lower(c, &mut recorder, right);
    recorder.add_unit(root);
    clauses.extend(recorder.take_proof().unwrap().0);
    let n = recorder.num_vars();
    drop(recorder);
    let mut a_local: Vec<_> = (0..n).map(|v| v < first_b).collect();
    for l in clauses[boundary..].iter().flatten() {
        a_local[l.var()] = false;
    }

    let mut sat = SatSolver::new();
    sat.reserve_vars(n);
    sat.enable_lrat(clauses.len() as u64, lrat::DEFAULT_CERT_MAX_BYTES);
    for (i, cl) in clauses.iter().enumerate() {
        if i % 1024 == 0 {
            p.remaining()?;
        }
        if !sat.add_orig_clause_lrat(i as u64 + 1, cl) {
            break;
        }
    }
    p.queries += 1;
    match sat.solve_with_assumptions_deadline(&[], None, p.deadline) {
        SolveStatus::Sat => {
            let mut model = vec![false; c.num_inputs() as usize];
            for node in 1..c.num_nodes() {
                if let Gate::Input(i) = c.gate(node)
                    && let Some(l) = b_map.try_cached_lit(Signal::from_node(node, false))
                {
                    model[i as usize] = sat.lit_val(l) == 1;
                }
            }
            return Ok(Report {
                status: "sat",
                model: Some(ctx.extract_model(&model)),
                ..Report::default()
            });
        }
        SolveStatus::Unknown => return Err(unknown("interpolation timeout")),
        SolveStatus::Unsat => {}
    }
    let trace = sat.take_lrat().unwrap();
    drop(sat);
    if trace.budget_exceeded || !trace.derived_empty {
        return Err(unknown("incomplete interpolation trace"));
    }

    let mut symbols = HashMap::new();
    for node in 1..c.num_nodes() {
        if let Gate::Input(_) = c.gate(node)
            && let Some(l) = a_map.try_cached_lit(Signal::from_node(node, false))
            && !a_local[l.var()]
        {
            let expr = allowed
                .remove(&node)
                .ok_or_else(|| "shared_vars omits an input used on both sides".to_string())?;
            symbols.insert(l.var(), expr);
        }
    }
    let mut labels = Circuit::new();
    let root = label_proof(p, &mut labels, clauses, boundary, &a_local, &trace.body)?;
    let term = serialize(&labels, root, &symbols, ctx)?;

    // Reparse and check both sides even when no external proof was requested.
    let i = p.formula(&term)?;
    if p.sat(&[left, i.inv()])? || p.sat(&[i, right])? {
        return Err(unknown("interpolant failed validation"));
    }
    Ok(Report {
        status: "unsat",
        claims: vec![
            ("cert_a", format!("(and {a} (not {term}))")),
            ("cert_b", format!("(and {term} {b})")),
        ],
        interpolant: Some(term),
        ..Report::default()
    })
}

// Negate the learned clause, then recover the unit pivots in hint order.
// Traverse the reasons backwards from the conflict, skipping any unused
// propagation. Resolution may derive a subclause: weakening preserves its
// partial interpolant. Variable marks suffice because all live literals
// in the resolvent are false under the same trail.
struct Replay {
    values: Vec<i8>,
    needed: Vec<bool>,
    trail: Vec<(usize, usize)>,
}

impl Replay {
    fn resolve(
        &mut self,
        c: &mut Circuit,
        clauses: &[Vec<Lit>],
        labels: &[Signal],
        a_local: &[bool],
        target: &[Lit],
        hints: &[usize],
    ) -> Proof<Signal> {
        for &l in target {
            self.values[l.var()] = if l.is_neg() { 1 } else { -1 };
        }
        let (&last, units) = hints
            .split_last()
            .ok_or_else(|| unknown("missing conflict"))?;
        for &id in units {
            let mut pivot = None;
            for &l in clauses
                .get(id)
                .ok_or_else(|| unknown("bad LRAT antecedent"))?
            {
                if self.values[l.var()] == (if l.is_neg() { -1 } else { 1 }) {
                    return Err(unknown("satisfied LRAT reason"));
                }
                if self.values[l.var()] == 0 && pivot.replace(l).is_some() {
                    return Err(unknown("non-unit LRAT reason"));
                }
            }
            let l = pivot.ok_or_else(|| unknown("missing LRAT pivot"))?;
            self.values[l.var()] = if l.is_neg() { -1 } else { 1 };
            self.trail.push((l.var(), id));
        }
        let conflict = clauses
            .get(last)
            .ok_or_else(|| unknown("bad conflict id"))?;
        let mut result = labels[last];
        for l in conflict {
            if self.values[l.var()] != (if l.is_neg() { 1 } else { -1 }) {
                return Err(unknown("LRAT hint did not reach conflict"));
            }
            self.needed[l.var()] = true;
        }
        for (v, id) in self.trail.drain(..).rev() {
            self.values[v] = 0;
            if !self.needed[v] {
                continue;
            }
            result = if a_local[v] {
                c.or(result, labels[id])
            } else {
                c.and(result, labels[id])
            };
            for l in &clauses[id] {
                self.needed[l.var()] = true;
            }
            self.needed[v] = false;
        }
        for l in target {
            self.values[l.var()] = 0;
            self.needed[l.var()] = false;
        }
        Ok(result)
    }
}

fn label_proof(
    p: &ProofSession,
    c: &mut Circuit,
    mut clauses: Vec<Vec<Lit>>,
    boundary: usize,
    a_local: &[bool],
    body: &[u8],
) -> Proof<Signal> {
    let n = a_local.len();
    let mut inputs = vec![None; n];
    let mut labels = vec![Signal::TRUE]; // LRAT clause IDs start at one
    for cl in &clauses[..boundary] {
        let mut projection = Signal::FALSE;
        for &l in cl {
            if !a_local[l.var()] {
                let s = *inputs[l.var()].get_or_insert_with(|| c.new_input_with_id(l.var() as u32));
                projection = c.or(projection, s.apply_inv(l.is_neg()));
            }
        }
        labels.push(projection);
    }
    labels.resize(clauses.len() + 1, Signal::TRUE); // B axioms
    clauses.insert(0, vec![]);
    let mut replay = Replay {
        values: vec![0; n],
        needed: vec![false; n],
        trail: vec![],
    };
    let mut pos = lrat::CERT_HEADER_SIZE;
    let mut lits = vec![];
    let mut hints = vec![];
    while let Some(id) = lrat::next_addition(body, &mut pos, &mut lits, &mut hints)
        .map_err(|_| unknown("malformed interpolation trace"))?
    {
        if id != clauses.len() {
            return Err(unknown("unexpected clause id"));
        }
        p.remaining()?;
        let s = replay.resolve(c, &clauses, &labels, a_local, &lits, &hints)?;
        if lits.is_empty() {
            return Ok(s);
        }
        clauses.push(std::mem::take(&mut lits));
        labels.push(s);
    }
    Err(unknown("missing empty clause"))
}

// Bind independent gates simultaneously at each depth. The only free
// leaves come from the checked shared bit map. Fresh let variables avoid
// both declared names and helper symbols.
fn serialize(
    c: &Circuit,
    root: Signal,
    symbols: &HashMap<usize, String>,
    ctx: &Smt2Ctx,
) -> Proof<String> {
    let order = c.reachable_topo(&[root]);
    let mut uses = vec![0usize; c.num_nodes()];
    let mut flatten = vec![false; c.num_nodes()];
    for &node in &order {
        let mut mark = |s: Signal| {
            uses[s.node()] += 1;
            flatten[s.node()] = !s.is_inv()
                && matches!(c.gate(node), Gate::And(..))
                && matches!(c.gate(s.node()), Gate::And(..));
        };
        match c.gate(node) {
            Gate::And(a, b) | Gate::Xor(a, b) => {
                mark(a);
                mark(b);
            }
            Gate::Ite(a, b, d) => {
                mark(a);
                mark(b);
                mark(d);
            }
            _ => {}
        }
    }
    let inline_and = |v: usize| flatten[v] && uses[v] == 1;
    let mut exprs = vec![String::new(); c.num_nodes()];
    let mut inline_depth = vec![0usize; c.num_nodes()];
    let mut depth = vec![0usize; c.num_nodes()];
    let mut layers: Vec<Vec<String>> = vec![vec![]];
    let read = |s: Signal, exprs: &[String]| {
        let text = &exprs[s.node()];
        if s.is_inv() {
            format!("(not {text})")
        } else {
            text.clone()
        }
    };
    for node in order {
        if inline_and(node) {
            continue;
        }
        let (op, args) = match c.gate(node) {
            Gate::Input(v) => {
                let text = symbols
                    .get(&(v as usize))
                    .ok_or_else(|| unknown("non-shared interpolant input"))?;
                if uses[node] < 2 || text.len() <= 16 {
                    exprs[node] = text.clone();
                    continue;
                }
                (text.as_str(), vec![])
            }
            Gate::ConstFalse => {
                exprs[node] = "false".into();
                continue;
            }
            Gate::And(a, b) => {
                // Flatten chains before parsing the generated term again.
                // Each absorbed gate has exactly one consumer.
                let mut stack = vec![b, a];
                let mut args = vec![];
                while let Some(s) = stack.pop() {
                    if inline_and(s.node())
                        && let Gate::And(l, r) = c.gate(s.node())
                    {
                        stack.extend([r, l]);
                    } else {
                        args.push(s);
                    }
                }
                ("and", args)
            }
            Gate::Xor(a, b) => ("xor", vec![a, b]),
            Gate::Ite(a, b, d) => ("ite", vec![a, b, d]),
        };
        let layer = 1 + args.iter().map(|s| depth[s.node()]).max().unwrap_or(0);
        let nested = 1 + args
            .iter()
            .map(|s| inline_depth[s.node()])
            .max()
            .unwrap_or(0);
        let args = args
            .into_iter()
            .map(|s| read(s, &exprs))
            .collect::<Vec<_>>()
            .join(" ");
        let rhs = if args.is_empty() {
            op.to_owned()
        } else {
            format!("({op} {args})")
        };
        if node == root.node() || (uses[node] == 1 && nested < 6) {
            exprs[node] = rhs;
            depth[node] = layer - 1;
            inline_depth[node] = nested;
            continue;
        }
        depth[node] = layer;
        let mut name = format!("k1!{node}");
        while ctx.lookup(&name).is_some() || ctx.macros.contains_key(&name) {
            name.push('!');
        }
        exprs[node] = name.clone();
        if layers.len() <= layer {
            layers.resize_with(layer + 1, Vec::new);
        }
        layers[layer].push(format!("({name} {rhs})"));
    }
    let mut term = String::new();
    for layer in &layers[1..] {
        term.push_str(&format!("(let ({}) ", layer.join(" ")));
    }
    term.push_str(&read(root, &exprs));
    term.push_str(&")".repeat(layers.len() - 1));
    Ok(term)
}
