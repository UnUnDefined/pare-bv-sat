//! Weighted partial MaxSAT over the persistent counterexample constraints.
//! For a split, the selector and both parameter vectors are synthesized
//! jointly, so each new counterexample constrains the selected arm.
use super::*;
type Params = BTreeMap<String, ModelVal>;
pub(crate) type Weight = (String, u64);

pub(crate) struct Options {
    pub costs: Option<Vec<Weight>>,
    pub predicates: Option<Vec<String>>,
}

pub(crate) struct Split {
    pub condition: String,
    pub yes: Params,
    pub no: Params,
}

pub(crate) struct Candidate {
    pub result: CegisSynthResult,
    pub cert: Option<(ObligationCert, u128)>,
    pub cost: Option<u64>,
    pub optimal: bool,
    pub lower_bound: Option<(ObligationCert, Vec<Vec<String>>)>,
    pub split: Option<Split>,
}

pub(in crate::smt2_parser) struct Objective {
    weights: Vec<Weight>,
    sum: Bv,
    best: Option<(u64, Params)>,
    examples: Vec<Vec<String>>,
}

impl Objective {
    pub(in crate::smt2_parser) fn record_examples(
        &mut self,
        examples: HashSet<Vec<String>>,
        nullary: bool,
    ) {
        if self.best.is_some() {
            self.examples = examples.into_iter().collect();
            if nullary {
                self.examples.push(vec![]);
            }
            self.examples.sort_unstable();
        }
    }

    pub(in crate::smt2_parser) fn compile(&mut self, ctx: &mut Smt2Ctx) -> Result<(), String> {
        let total = self
            .weights
            .iter()
            .try_fold(0u64, |v, (_, n)| v.checked_add(*n))
            .ok_or("cost sum exceeds u64")?;
        // All partial sums fit even if every penalty holds simultaneously.
        let width = (64 - total.leading_zeros() as usize).max(1);
        let zero = Bv::zero(width);
        let mut sum = zero.clone();
        for (expr, weight) in &self.weights {
            let cmds = parse_commands(expr)?;
            let signals = lower_constraint_list_in_ctx(ctx, &cmds)??;
            let [condition] = signals.as_slice() else {
                return Err("expected one cost predicate".into());
            };
            let term = ctx
                .solver
                .bv_ite(*condition, &Bv::constant(*weight, width), &zero);
            sum = ctx.solver.bv_add_carry(&sum, &term, Signal::FALSE).0;
        }
        self.sum = sum;
        Ok(())
    }

    /// Called only after universal validation. Keep the incumbent (and
    /// its proof in the caller's sink) until another candidate is verified.
    pub(in crate::smt2_parser) fn tighten(&mut self, s: &mut Smt2Session, params: &Params) -> bool {
        let nodes = s.ctx.eval_all_nodes_from_sat();
        let cost = self.sum.bits.iter().enumerate().fold(0u64, |v, (i, b)| {
            v | (u64::from(nodes[b.node()] ^ b.is_inv()) << i)
        });
        self.best = Some((cost, params.clone()));
        if cost == 0 {
            return false;
        }
        let bound = s
            .ctx
            .solver
            .bv_ult(&self.sum, &Bv::constant(cost, self.sum.width()));
        s.assert_signal(bound);
        true
    }
}

fn search(
    req: &CegisSynthRequest,
    costs: Option<Vec<Weight>>,
    budget: Option<usize>,
) -> Result<Candidate, String> {
    let start = Instant::now();
    let mut cert = None;
    let mut obj = costs.map(|weights| Objective {
        weights,
        sum: Bv::zero(1),
        best: None,
        examples: vec![],
    });
    let mut result = cegis_synth_inner(req, budget.map(|n| (n, &mut cert)), obj.as_mut())?;
    let mut cost = None;
    let mut optimal = false;
    let mut lower_bound = None;
    if let Some(obj) = obj
        && let Some((value, params)) = obj.best
    {
        // UNSAT on a finite subset of inputs already excludes any
        // cheaper universal solution. Zero is the absolute lower bound.
        optimal = value == 0 || result.status == SolveStatus::Unsat;
        result.status = SolveStatus::Sat;
        result.params = params;
        cost = Some(value);
        if optimal
            && value > 0
            && let Some(limit) = budget
            && let Some((ob, us)) = &mut cert
            && let crate::bv_cert::CertOutcome::Certified(art) = &ob.outcome
        {
            let t = Instant::now();
            let deadline =
                (req.timeout_ms != 0).then(|| start + Duration::from_millis(req.timeout_ms));
            let proof = if art.bytes.len() >= limit {
                ObligationCert::budget_exceeded("no space for cost proof")
            } else {
                discovery_cert::certify_cost_bound(
                    req,
                    &obj.weights,
                    value,
                    &obj.examples,
                    deadline,
                    limit - art.bytes.len(),
                )?
            };
            *us += t.elapsed().as_micros();
            lower_bound = Some((proof, obj.examples));
        }
    }
    Ok(Candidate {
        result,
        cert,
        cost,
        optimal,
        lower_bound,
        split: None,
    })
}

fn symbol(name: &str) -> Result<String, String> {
    abduction::symbol(name).map_err(|_| format!("invalid synthesis symbol '{name}'"))
}

fn guard_grammar(
    req: &CegisSynthRequest,
    mut predicates: Vec<String>,
) -> Result<Vec<String>, String> {
    let mut ctx = Smt2Ctx::new();
    let helpers = parse_commands(&req.helpers_smt2)?;
    if let Some(err) = exec_helper_defs_in_ctx(&mut ctx, &helpers.iter().collect::<Vec<_>>())? {
        return Err(err);
    }
    let default = predicates.is_empty();
    for v in &req.inputs {
        let name = symbol(&v.name)?;
        if v.width == 0 {
            ctx.declare_var(&v.name, DeclSort::Bool);
            if default {
                predicates.push(name);
            }
        } else {
            ctx.declare_var(&v.name, DeclSort::BitVec(v.width));
            if default {
                predicates.push(format!("(= {name} (_ bv0 {}))", v.width));
                for i in (0..v.width).rev() {
                    predicates.push(format!("(= ((_ extract {i} {i}) {name}) #b1)"));
                }
            }
        }
    }
    // Lower with only inputs in scope. A split condition cannot capture
    // a sketch parameter, even through a helper call.
    for pred in &mut predicates {
        *pred = expression(pred)?;
        lower_constraint_list_in_ctx(&mut ctx, &parse_commands(pred)?)??;
    }
    Ok(predicates)
}

fn smt(node: &Sexp<'_>) -> String {
    owned_sexp_to_smt2(&OwnedSexp::from_sexp(node))
}

fn branch_body(req: &CegisSynthRequest, helpers: &mut String) -> Result<String, String> {
    let nodes = parse_commands(&req.sketch_smt2)?;
    let (defs, expr) = split_optional_defs_and_expr(&nodes, "sketch_smt2")?;
    let mut body = smt(expr);
    let mut functions = vec![];
    // Move local nullary definitions inside the two parameter bindings.
    for def in defs.into_iter().rev() {
        let items = def.as_list().unwrap();
        if items[0].sym() != Some("define-fun") {
            continue;
        }
        if items[2].as_list().is_some_and(|p| p.is_empty()) {
            body = format!("(let (({} {})) {body})", smt(&items[1]), smt(&items[4]));
        } else {
            functions.push(smt(def));
        }
    }
    for def in functions.iter().rev() {
        helpers.push('\n');
        helpers.push_str(def);
    }
    Ok(body)
}

pub(crate) fn synthesize(
    req: &CegisSynthRequest,
    opts: Options,
    budget: Option<usize>,
) -> Result<Candidate, String> {
    let start = Instant::now();
    let mut straight = search(req, opts.costs.clone(), budget)?;
    let Some(predicates) = opts.predicates else {
        return Ok(straight);
    };
    if straight.result.status != SolveStatus::Unsat || req.inputs.is_empty() {
        return Ok(straight);
    }
    if req.sketch_smt2.trim().is_empty() {
        return Err("branchless split requires sketch_smt2".into());
    }
    let predicates = guard_grammar(req, predicates)?;
    let mut joint = req.clone();
    // Reserve names outside the caller's entire vocabulary, including
    // quoted identifiers, unused declarations and inner let variables.
    let mut prefix = "k1!split".to_string();
    while [
        &req.helpers_smt2,
        &req.spec_smt2,
        &req.sketch_smt2,
        &req.precond_smt2,
        &req.param_constraints_smt2,
    ]
    .into_iter()
    .chain(predicates.iter())
    .any(|s| s.contains(&prefix))
        || req
            .inputs
            .iter()
            .chain(&req.params)
            .any(|v| v.name.contains(&prefix))
    {
        prefix.push('!');
    }
    let forbidden: HashSet<_> = req.params.iter().map(|p| p.name.as_str()).collect();
    for text in [&req.spec_smt2, &req.precond_smt2] {
        for node in parse_commands(text)? {
            abduction::reject_free(&node, &forbidden, &mut vec![])
                .map_err(|_| "split spec and precondition must be input-only")?;
        }
    }
    let mut bindings = vec![];
    for (i, p) in req.params.iter().enumerate() {
        let name = format!("{prefix}!{i}");
        bindings.push(format!("({} {name})", symbol(&p.name)?));
        joint.params.push(SynthVar {
            name,
            width: p.width,
        });
    }
    let bind = |term: &str| format!("(let ({}) {term})", bindings.join(" "));
    for node in parse_commands(&req.param_constraints_smt2)? {
        let term = expression(&smt(&node))?;
        joint
            .param_constraints_smt2
            .push_str(&format!("\n(assert {})", bind(&term)));
    }
    let mut costs = opts.costs;
    if let Some(w) = &mut costs {
        let other = w
            .iter()
            .map(|(s, n)| Ok((bind(&expression(s)?), *n)))
            .collect::<Result<Vec<_>, String>>()?;
        w.extend(other);
    }
    let selector = format!("{prefix}!which");
    let cond = if predicates.len() == 1 {
        predicates[0].clone()
    } else {
        let n = predicates.len();
        let width = (usize::BITS - n.leading_zeros()) as usize;
        joint.params.push(SynthVar {
            name: selector.clone(),
            width,
        });
        joint
            .param_constraints_smt2
            .push_str(&format!("\n(assert (bvult {selector} (_ bv{n} {width})))"));
        combine(
            "or",
            predicates
                .iter()
                .enumerate()
                .map(|(i, s)| format!("(and (= {selector} (_ bv{i} {width})) {s})"))
                .collect(),
        )
    };
    let body = branch_body(req, &mut joint.helpers_smt2)?;
    joint.sketch_smt2 = format!("(ite {cond} {body} {})", bind(&body));
    if req.timeout_ms > 0 {
        let Some(left) = Duration::from_millis(req.timeout_ms).checked_sub(start.elapsed()) else {
            straight.result.status = SolveStatus::Unknown;
            straight.result.reason = Some("split timeout".into());
            return Ok(straight);
        };
        joint.timeout_ms = left.as_millis().max(1) as u64;
    }
    let mut candidate = search(&joint, costs, budget)?;
    let result = &mut candidate.result;
    result.rounds += straight.result.rounds;
    result.cex_count += straight.result.cex_count;
    result.elapsed_us = start.elapsed().as_micros();
    if result.status == SolveStatus::Sat {
        let idx = match result.params.remove(&selector) {
            Some(ModelVal::BvHex(s)) => usize::from_str_radix(s.trim_start_matches("0x"), 16)
                .map_err(|_| "invalid selector")?,
            _ => 0,
        };
        let mut no = Params::new();
        for (i, p) in req.params.iter().enumerate() {
            no.insert(
                p.name.clone(),
                result
                    .params
                    .remove(&format!("{prefix}!{i}"))
                    .ok_or("missing branch parameter")?,
            );
        }
        candidate.split = Some(Split {
            condition: predicates.get(idx).ok_or("invalid split selector")?.clone(),
            yes: std::mem::take(&mut result.params),
            no,
        });
    }
    Ok(candidate)
}
