//! Untrusted discovery. Every certificate is rebuilt from the caller's
//! declarations and a refutation in the original SMT vocabulary.
mod interpolation;
mod synthesis;
use super::*;
use crate::sat::SatSolver;
use abduction::{Proof, ProofSession, Stop};
pub(super) use synthesis::Objective;
pub(crate) use synthesis::{Options, Weight, synthesize};

pub(crate) struct Term {
    pub id: String,
    pub smt2: String,
    pub width: Option<usize>,
}

pub(crate) enum Query {
    Craig {
        a: String,
        b: String,
        shared: Vec<String>,
    },
    Subsets {
        terms: Vec<Term>,
        goal: String,
        exclusions: bool,
        mus: bool,
        mcs: bool,
        limit: usize,
    },
    Backbone {
        terms: Vec<Term>,
        bits: bool,
        equiv: bool,
    },
}

pub(crate) struct Mask {
    pub id: String,
    pub zero: String,
    pub one: String,
}

#[derive(Default)]
pub(crate) struct Report {
    pub status: &'static str,
    pub reason: Option<String>,
    pub mus: Option<Vec<String>>,
    pub corrections: Option<Vec<Vec<String>>>,
    pub masks: Option<Vec<Mask>>,
    pub pairs: Vec<[String; 2]>,
    pub claims: Vec<(&'static str, String)>,
    pub queries: usize,
    pub interpolant: Option<String>,
    pub model: Option<BTreeMap<String, ModelVal>>,
}

pub(crate) fn analyze(base: &str, query: Query, ms: u64) -> Result<Report, String> {
    let mut p = ProofSession::new(ms)?;
    let result = (|| {
        p.load(base)?;
        match query {
            Query::Craig { a, b, shared } => {
                interpolation::interpolate(&mut p, base, &a, &b, &shared)
            }
            Query::Subsets {
                terms,
                goal,
                exclusions,
                mus,
                mcs,
                limit,
            } => subsets(&mut p, terms, &goal, exclusions, mus, mcs, limit),
            Query::Backbone { terms, bits, equiv } => backbone(&mut p, terms, bits, equiv),
        }
    })();
    let mut report = match result {
        Ok(r) => r,
        Err(Stop::Invalid(e)) => return Err(e),
        Err(Stop::Unknown(e)) => Report {
            status: "unknown",
            reason: Some(e),
            ..Report::default()
        },
    };
    report.queries = p.queries;
    Ok(report)
}

fn combine(op: &str, terms: Vec<String>) -> String {
    match terms.len() {
        0 => (op == "and").to_string(),
        1 => terms.into_iter().next().unwrap(),
        _ => format!("({op} {})", terms.join(" ")),
    }
}

// Canonicalize before embedding a caller term. In particular, a trailing
// line comment must never swallow an enclosing operator or another term.
fn expression(text: &str) -> Result<String, String> {
    let nodes = parse_commands(text)?;
    let [node] = nodes.as_slice() else {
        return Err("expected exactly one SMT expression".into());
    };
    let body = match node.as_list() {
        Some([head, body]) if head.sym() == Some("assert") => body,
        _ => node,
    };
    Ok(owned_sexp_to_smt2(&OwnedSexp::from_sexp(body)))
}

fn pure(p: &ProofSession) -> Proof<()> {
    if !p.sess.ctx.ack_sites.is_empty()
        || !p.sess.ctx.ufs.is_empty()
        || p.sess
            .ctx
            .declared
            .iter()
            .any(|(_, v)| matches!(v, TermVal::Array(_)))
    {
        return Err(Stop::Unknown("proof synthesis requires pure QF_BV".into()));
    }
    Ok(())
}

fn lower(p: &mut ProofSession, s: Signal) -> Lit {
    let bv = &mut p.sess.ctx.solver;
    bv.lowerer.lower(&bv.circuit, &mut bv.sat, s)
}

fn probe(p: &mut ProofSession, assumptions: &[Lit], core: Option<&mut Vec<usize>>) -> Proof<bool> {
    p.remaining()?;
    if p.sess.base_unsat {
        return Ok(false);
    }
    p.queries += 1;
    let sat = &mut p.sess.ctx.solver.sat;
    let status = match core {
        Some(c) => sat.solve_with_core(assumptions, None, p.deadline, Some(c)),
        None => sat.solve_with_assumptions_deadline(assumptions, None, p.deadline),
    };
    match status {
        SolveStatus::Unknown => Err(Stop::Unknown("timeout".into())),
        SolveStatus::Sat => Ok(true),
        SolveStatus::Unsat => Ok(false),
    }
}

// Only a successful SAT probe makes an element essential. Never return a
// partially minimized core as minimal when a probe runs out of time.
fn shrink(p: &mut ProofSession, lits: &[Lit], mut ids: Vec<usize>) -> Proof<Vec<usize>> {
    let mut i = 0;
    while i < ids.len() {
        let removed = ids.remove(i);
        let trial: Vec<_> = ids.iter().map(|&j| lits[j]).collect();
        if probe(p, &trial, None)? {
            ids.insert(i, removed);
            i += 1;
        }
    }
    Ok(ids)
}

// Grow a satisfying model to a maximal satisfiable subset and block it
// and its subsets. All future seeds already contain a true literal of
// each blocking clause, so growing them preserves original maximality.
fn corrections(p: &mut ProofSession, lits: &[Lit], limit: usize) -> Proof<Vec<Vec<usize>>> {
    let mut out = vec![];
    while out.len() < limit && probe(p, &[], None)? {
        let mut kept = vec![];
        let mut removed = vec![];
        for (i, &l) in lits.iter().enumerate() {
            if p.sess.ctx.solver.sat.lit_val(l) == 1 {
                kept.push(l)
            } else {
                removed.push(i)
            }
        }
        let mut drop = vec![];
        for i in removed {
            kept.push(lits[i]);
            if !probe(p, &kept, None)? {
                kept.pop();
                drop.push(i);
            }
        }
        let block: Vec<_> = drop.iter().map(|&i| lits[i]).collect();
        out.push(drop);
        if block.is_empty() || !p.sess.ctx.solver.sat.add_clause(&block) {
            break;
        }
    }
    Ok(out)
}

// Dual query: enumerate *minimal refutations* using negated guards.
// A separate selector solver blocks supersets of a MUS and subsets of
// a satisfiable seed. Its clauses never constrain the object formula.
fn exclusions(
    p: &mut ProofSession,
    lits: &[Lit],
    first: Vec<usize>,
    limit: usize,
) -> Proof<Vec<Vec<usize>>> {
    let mut map = SatSolver::new();
    map.reserve_vars(lits.len());
    let mut out = vec![];
    let mut next = Some(first);
    while out.len() < limit {
        if let Some(core) = next.take() {
            let block: Vec<_> = core.iter().map(|&i| Lit::neg_var(i)).collect();
            out.push(core);
            if out.len() == limit || !map.add_clause(&block) {
                break;
            }
        }
        p.remaining()?;
        match map.solve_with_assumptions_deadline(&[], None, p.deadline) {
            SolveStatus::Unsat => break,
            SolveStatus::Unknown => return Err(Stop::Unknown("timeout".into())),
            SolveStatus::Sat => {}
        }
        // Try a maximal unexplored seed, to avoid enumerating every subset.
        let mut seed: Vec<_> = (0..lits.len())
            .filter(|&i| map.model_value(i))
            .map(Lit::pos)
            .collect();
        let rest: Vec<_> = (0..lits.len()).filter(|&i| !map.model_value(i)).collect();
        for i in rest {
            seed.push(Lit::pos(i));
            match map.solve_with_assumptions_deadline(&seed, None, p.deadline) {
                SolveStatus::Unsat => {
                    seed.pop();
                }
                SolveStatus::Unknown => return Err(Stop::Unknown("timeout".into())),
                SolveStatus::Sat => {}
            }
        }
        seed.sort_unstable();
        let trial: Vec<_> = seed.iter().map(|s| lits[s.var()]).collect();
        let mut core = vec![];
        if probe(p, &trial, Some(&mut core))? {
            let block: Vec<_> = (0..lits.len())
                .map(Lit::pos)
                .filter(|i| seed.binary_search(i).is_err())
                .collect();
            if !map.add_clause(&block) {
                break;
            }
        } else {
            next = Some(shrink(
                p,
                lits,
                core.iter().map(|&i| seed[i].var()).collect(),
            )?);
        }
    }
    Ok(out)
}

fn subsets(
    p: &mut ProofSession,
    terms: Vec<Term>,
    goal: &str,
    guards: bool,
    mus: bool,
    mcs: bool,
    limit: usize,
) -> Proof<Report> {
    let goal = expression(goal)?;
    let hard = p.formula(&goal)?;
    p.sess.assert_signal(hard);
    let mut lits = vec![];
    let mut predicates = vec![];
    for t in &terms {
        p.remaining()?;
        let mut expr = expression(&t.smt2)?;
        if guards {
            expr = format!("(not {expr})");
        }
        let sig = p.formula(&expr)?;
        lits.push(lower(p, sig));
        predicates.push(expr);
    }
    pure(p)?;
    let mut core = vec![];
    let sat = probe(p, &lits, Some(&mut core))?;
    let mut report = Report {
        status: if sat { "sat" } else { "unsat" },
        ..Report::default()
    };
    let names = |set: &Vec<usize>| set.iter().map(|&i| terms[i].id.clone()).collect::<Vec<_>>();
    let selected =
        |set: &[usize]| combine("and", set.iter().map(|&i| predicates[i].clone()).collect());
    if !sat && (mus || guards) {
        core = shrink(p, &lits, core)?;
        if mus {
            report.mus = Some(names(&core));
            report
                .claims
                .push(("cert", format!("(and {goal} {})", selected(&core))));
        }
    }
    if mcs {
        let sets = if guards {
            if sat {
                vec![]
            } else {
                exclusions(p, &lits, core, limit)?
            }
        } else {
            corrections(p, &lits, limit)?
        };
        let mut bad = vec![];
        for set in &sets {
            if guards {
                bad.push(selected(set));
            } else if !set.is_empty() {
                let keep: Vec<_> = (0..lits.len())
                    .filter(|i| set.binary_search(i).is_err())
                    .collect();
                let restore = combine("or", set.iter().map(|&i| predicates[i].clone()).collect());
                bad.push(format!("(and {} {restore})", selected(&keep)));
            }
        }
        if !sat {
            let role = if report.claims.is_empty() {
                "cert"
            } else {
                "mcs_cert"
            };
            if !bad.is_empty() {
                report
                    .claims
                    .push((role, format!("(and {goal} {})", combine("or", bad))));
            } else if report.claims.is_empty() {
                // With a positive cap and no correction the hard part
                // itself is inconsistent. With a zero cap prove all softs.
                let claim = if limit == 0 {
                    format!("(and {goal} {})", combine("and", predicates))
                } else {
                    goal
                };
                report.claims.push((role, claim));
            }
        }
        report.corrections = Some(sets.iter().map(names).collect());
    }
    Ok(report)
}

struct Word {
    expr: String,
    boolean: bool,
    bits: Vec<Signal>,
}

impl Word {
    fn as_bv(&self) -> String {
        if self.boolean {
            format!("(ite {} #b1 #b0)", self.expr)
        } else {
            self.expr.clone()
        }
    }
}

fn binary(bits: &[bool]) -> String {
    let digits: String = bits
        .iter()
        .rev()
        .map(|&b| if b { '1' } else { '0' })
        .collect();
    format!("#b{digits}")
}

// Simulate only models of the path condition. A distinguishing SAT model
// refines all remaining signatures. A signature match is never a proof.
fn refine(p: &ProofSession, signatures: &mut [u64]) {
    for (s, v) in signatures
        .iter_mut()
        .zip(p.sess.ctx.eval_all_nodes_from_sat())
    {
        *s = (*s << 1) | u64::from(v);
    }
}

fn signature(s: Signal, signatures: &[u64]) -> u64 {
    signatures[s.node()] ^ if s.is_inv() { u64::MAX } else { 0 }
}

fn backbone(p: &mut ProofSession, terms: Vec<Term>, bits: bool, equiv: bool) -> Proof<Report> {
    let mut words = vec![];
    for t in &terms {
        p.remaining()?;
        let expr = expression(&t.smt2)?;
        let nodes = parse_commands(&expr)?;
        let (boolean, signals) = match p.sess.ctx.lower_term(&nodes[0]) {
            Ok(TermVal::Bv(b)) => (false, b.bits),
            Ok(TermVal::Bool(s)) => (true, vec![s]),
            Ok(TermVal::Array(_)) => return Err("expected Bool or bit-vector".to_string().into()),
            Err(LowerError::Unsupported(e)) => return Err(Stop::Unknown(e.0)),
            Err(LowerError::Parse(e)) => return Err(e.into()),
        };
        if t.width
            .is_some_and(|w| w != signals.len() && !(boolean && w == 0))
        {
            return Err(format!("width mismatch for '{}'", t.id).into());
        }
        words.push(Word {
            expr,
            boolean,
            bits: signals,
        });
    }
    pure(p)?;
    if !probe(p, &[], None)? {
        return Ok(Report {
            status: "unsat",
            claims: vec![("cert", "true".into())],
            ..Report::default()
        });
    }
    let mut report = Report {
        status: "sat",
        ..Report::default()
    };
    let initial = p.sess.ctx.eval_all_nodes_from_sat();
    let mut signatures: Vec<_> = initial
        .iter()
        .map(|&v| if v { u64::MAX } else { 0 })
        .collect();
    let mut facts = vec![];
    let mut masks = vec![];
    let mut known = HashMap::new();
    if bits {
        for (t, word) in terms.iter().zip(&words) {
            let mut zero = vec![false; word.bits.len()];
            let mut one = zero.clone();
            for (i, &s) in word.bits.iter().enumerate() {
                let value = initial[s.node()] ^ s.is_inv();
                let opposite = s.apply_inv(value);
                if signature(opposite, &signatures) != 0 {
                    continue;
                }
                let forced = if let Some(&f) = known.get(&opposite) {
                    f
                } else if opposite.is_const() {
                    true
                } else {
                    let lit = lower(p, opposite);
                    let f = !probe(p, &[lit], None)?;
                    if !f {
                        refine(p, &mut signatures);
                    }
                    known.insert(opposite, f);
                    f
                };
                if forced {
                    if value { one[i] = true } else { zero[i] = true }
                }
            }
            let mask: Vec<_> = zero.iter().zip(&one).map(|(&a, &b)| a || b).collect();
            if mask.contains(&true) {
                if word.boolean {
                    facts.push(if one[0] {
                        word.expr.clone()
                    } else {
                        format!("(not {})", word.expr)
                    });
                } else {
                    facts.push(format!(
                        "(= (bvand {} {}) {})",
                        word.expr,
                        binary(&mask),
                        binary(&one)
                    ));
                }
            }
            masks.push(Mask {
                id: t.id.clone(),
                zero: bits_to_hex_string(&zero),
                one: bits_to_hex_string(&one),
            });
        }
    }
    if equiv {
        // Sweep representatives. Transitivity supplies every pair within
        // each proven class, while the certificate only needs a spanning tree.
        let mut classes: Vec<Vec<usize>> = vec![];
        'word: for (i, w) in words.iter().enumerate() {
            for group in &mut classes {
                p.remaining()?;
                let r = &words[group[0]];
                if r.bits.len() != w.bits.len()
                    || r.bits
                        .iter()
                        .zip(&w.bits)
                        .any(|(&a, &b)| signature(a, &signatures) != signature(b, &signatures))
                {
                    continue;
                }
                if r.bits != w.bits {
                    let c = &mut p.sess.ctx.solver.circuit;
                    let differences: Vec<_> = r
                        .bits
                        .iter()
                        .zip(&w.bits)
                        .map(|(&a, &b)| c.xor(a, b))
                        .collect();
                    let diff = c.or_many(&differences);
                    let lit = lower(p, diff);
                    if probe(p, &[lit], None)? {
                        refine(p, &mut signatures);
                        continue;
                    }
                }
                facts.push(format!("(= {} {})", r.as_bv(), w.as_bv()));
                for &j in group.iter() {
                    report
                        .pairs
                        .push([terms[j].id.clone(), terms[i].id.clone()]);
                }
                group.push(i);
                continue 'word;
            }
            classes.push(vec![i]);
        }
    }
    report.masks = Some(masks);
    report
        .claims
        .push(("cert", format!("(not {})", combine("and", facts))));
    Ok(report)
}
