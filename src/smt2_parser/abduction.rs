//! Guard and inductive invariant inference for the incremental SMT session.
use super::*;

#[derive(Debug, Clone)]
pub struct AbduceGuardResult {
    /// `"vacuous"` (inconsistent base), `"always"` (already UNSAT without any guard), `"proved"` (exact tightest guard found),
    /// `"proved_partial"` (sound guard found before timeout), `"unsatisfiable"` (no guard in
    /// the requested family works), or `"unknown"`.
    pub status: &'static str,
    pub guard_smt2: Option<String>,
    pub bound: Option<u64>,
    pub bound_hex: Option<String>,
    pub non_vacuous: bool,
    pub exact: bool,
    pub sat_queries: usize,
    pub elapsed_us: u128,
    pub reason: Option<String>,
}

fn format_bv_smt2_const(val: u64, width: usize) -> String {
    if width % 4 == 0 {
        let digits = width / 4;
        format!("#x{:0width$x}", val, width = digits)
    } else {
        format!("(_ bv{val} {width})")
    }
}

pub(super) enum Stop {
    Invalid(String),
    Unknown(String),
}

impl From<String> for Stop {
    fn from(e: String) -> Self {
        Self::Invalid(e)
    }
}
pub(super) type Proof<T> = Result<T, Stop>;

/// One budget and one base context across all obligations. Anything beyond
/// the base is a temporary assumption. Read models before popping the frame.
pub(super) struct ProofSession {
    pub(super) sess: Smt2Session,
    pub(super) start: Instant,
    pub(super) deadline: Option<Instant>,
    pub(super) queries: usize,
}

impl ProofSession {
    pub(super) fn new(ms: u64) -> Result<Self, String> {
        let start = Instant::now();
        let deadline = if ms == 0 {
            None
        } else {
            Some(
                start
                    .checked_add(Duration::from_millis(ms))
                    .ok_or("timeout out of range")?,
            )
        };
        Ok(Self {
            sess: Smt2Session::new(),
            start,
            deadline,
            queries: 0,
        })
    }

    pub(super) fn remaining(&self) -> Proof<u64> {
        match self.deadline {
            None => Ok(0),
            Some(d) => {
                let left = d.saturating_duration_since(Instant::now());
                if left.is_zero() {
                    return Err(Stop::Unknown("timeout".into()));
                }
                Ok(left.as_millis().max(1) as u64)
            }
        }
    }

    pub(super) fn load(&mut self, base: &str) -> Proof<()> {
        let cmds = parse_commands(base)?;
        let mut names = HashSet::new();
        for node in &cmds {
            let items = node
                .as_list()
                .ok_or_else(|| "expected a base command".to_owned())?;
            match items.first().and_then(Sexp::sym) {
                Some("declare-const" | "declare-fun" | "define-fun") => {
                    let name = items
                        .get(1)
                        .and_then(Sexp::sym)
                        .ok_or_else(|| "missing declaration name".to_owned())?;
                    if !names.insert(name) {
                        return Err(Stop::Invalid(format!("duplicate base symbol '{name}'")));
                    }
                }
                Some("assert" | "set-logic" | "set-option" | "set-info") => {}
                _ => {
                    return Err(Stop::Invalid(
                        "base expects declarations, helpers and assertions only".into(),
                    ));
                }
            }
        }
        self.sess.exec_commands(&cmds, self.remaining()?, false)?;
        if let Some(reason) = &self.sess.unsupported_reason {
            return Err(Stop::Unknown(reason.clone()));
        }
        Ok(())
    }

    fn terms(&mut self, nodes: &[Sexp<'_>]) -> Proof<Signal> {
        if nodes.is_empty() {
            return Err(Stop::Invalid("expected a Boolean expression".into()));
        }
        let sigs =
            lower_constraint_list_in_ctx(&mut self.sess.ctx, nodes)?.map_err(Stop::Unknown)?;
        Ok(self.and(sigs))
    }

    pub(super) fn formula(&mut self, text: &str) -> Proof<Signal> {
        self.terms(&parse_commands(text)?)
    }

    fn and(&mut self, sigs: impl IntoIterator<Item = Signal>) -> Signal {
        sigs.into_iter()
            .fold(Signal::TRUE, |a, b| self.sess.ctx.solver.circuit.and(a, b))
    }

    fn probe<T>(
        &mut self,
        assumptions: &[Signal],
        read: impl FnOnce(&Smt2Session) -> T,
    ) -> Proof<Option<T>> {
        self.remaining()?;
        self.sess.push(1);
        for &sig in assumptions {
            self.sess.assert_signal(sig);
        }
        let result = self.remaining().and_then(|ms| {
            self.queries += 1;
            let r = self.sess.check_sat(ms, false);
            match r.status {
                SolveStatus::Sat => Ok(Some(read(&self.sess))),
                SolveStatus::Unsat => Ok(None),
                SolveStatus::Unknown => Err(Stop::Unknown(r.reason.unwrap_or("unknown".into()))),
            }
        });
        self.sess.pop(1)?;
        self.remaining()?;
        result
    }

    pub(super) fn sat(&mut self, assumptions: &[Signal]) -> Proof<bool> {
        Ok(self.probe(assumptions, |_| ())?.is_some())
    }

    fn bv(&self, name: &str) -> Proof<Bv> {
        match self.sess.ctx.lookup(name) {
            Some(TermVal::Bv(v)) => Ok(v),
            _ => Err(Stop::Invalid(format!(
                "'{name}' must be a declared bit-vector"
            ))),
        }
    }
}

pub(super) fn symbol(name: &str) -> Proof<String> {
    if name.is_empty()
        || name.contains(['|', '\\'])
        || matches!(
            name,
            "true" | "false" | "let" | "_" | "as" | "forall" | "exists"
        )
    {
        return Err(Stop::Invalid(format!("invalid state symbol '{name}'")));
    }
    Ok(owned_sexp_to_smt2(&sym_to_owned_sexp(name)))
}

/// Original unary API.
pub fn abduce_interval_guard(
    base_smt2: &str,
    bad_cond: &str,
    target_var: &str,
    mode: &str,
    timeout_ms: u64,
) -> Result<AbduceGuardResult, String> {
    abduce_guard(base_smt2, bad_cond, target_var, mode, None, timeout_ms)
}

/// Search in order of increasing restrictiveness. Relational bounds denote
/// the minimum additional gap or headroom, including zero.
pub fn abduce_guard(
    base_smt2: &str,
    bad_cond: &str,
    target_var: &str,
    mode: &str,
    var2: Option<&str>,
    timeout_ms: u64,
) -> Result<AbduceGuardResult, String> {
    let mut p = ProofSession::new(timeout_ms)?;
    let mut out = AbduceGuardResult {
        status: "unsatisfiable",
        guard_smt2: None,
        bound: None,
        bound_hex: None,
        non_vacuous: false,
        exact: true,
        sat_queries: 0,
        elapsed_us: 0,
        reason: None,
    };
    let result = (|| -> Proof<()> {
        p.load(base_smt2)?;
        // Finding a model for a large arithmetic base can cost more
        // than checking a guard. Give CDCL corresponding low bits
        // together so carries propagate across words early. Only boost
        // inputs already in the base CNF, without lowering unused terms.
        let ctx = &mut p.sess.ctx;
        if ctx.solver.sat.num_vars() >= 1024 {
            let mut bits = Vec::new();
            for (_, term) in &ctx.declared {
                if let TermVal::Bv(word) = term {
                    for (bit, &sig) in word.bits.iter().enumerate() {
                        if let Some(lit) = ctx.solver.lowerer.try_cached_lit(sig) {
                            bits.push((bit, lit.var()));
                        }
                    }
                }
            }
            bits.sort_by_key(|&(bit, _)| bit);
            let vars: Vec<_> = bits.into_iter().map(|(_, v)| v).collect();
            ctx.solver.sat.focus_vars(&vars);
        }
        if !p.sat(&[])? {
            out.status = "vacuous";
            return Ok(());
        }
        let x = p.bv(target_var)?;
        let w = x.width();
        if !(1..=64).contains(&w) {
            return Err(Stop::Unknown(format!(
                "guard requires width 1..=64, got {w}"
            )));
        }
        let max = u64::MAX >> (64 - w);
        let a = symbol(target_var)?;
        let b = match mode {
            "ule" | "uge" | "nonzero" => String::new(),
            "rel_ult" | "rel_ule" | "no_uadd_ovf" => {
                let other = var2.ok_or_else(|| "relational guards require var2".to_owned())?;
                if p.bv(other)?.width() != w {
                    return Err(Stop::Invalid("guard operands must have equal width".into()));
                }
                symbol(other)?
            }
            _ => return Err(Stop::Invalid(format!("unsupported guard mode '{mode}'"))),
        };
        // Keep local definitions in bad available for lowering without
        // letting any of its assertions leak into the feasibility check.
        let bad_nodes = parse_commands(bad_cond)?;
        let mut body = Vec::new();
        for node in bad_nodes {
            if let Some(items) = node.as_list()
                && matches!(
                    items.first().and_then(Sexp::sym),
                    Some("declare-const" | "declare-fun" | "define-fun")
                )
            {
                let name = items
                    .get(1)
                    .and_then(Sexp::sym)
                    .ok_or_else(|| "missing name".to_string())?;
                if p.sess.ctx.lookup(name).is_some()
                    || p.sess.ctx.macros.contains_key(name)
                    || p.sess.ctx.ufs.contains_key(name)
                {
                    return Err(Stop::Invalid(format!("bad shadows '{name}'")));
                }
                p.sess.exec_commands(&[node], p.remaining()?, false)?;
                if let Some(reason) = &p.sess.unsupported_reason {
                    return Err(Stop::Unknown(reason.clone()));
                }
            } else {
                body.push(node);
            }
        }
        let bad = p.terms(&body)?;
        let lit = |n| format_bv_smt2_const(n, w);
        let Some(first) = p.probe(&[bad], |s| s.eval_bv_u64_from_sat(&x))? else {
            out.status = "always";
            out.non_vacuous = true;
            out.guard_smt2 = Some("true".into());
            out.bound = Some(max);
            out.bound_hex = Some(lit(max));
            return Ok(());
        };
        // k=0 is weakest. A bad witness rules out all weaker bounds.
        // A vacuous candidate rules out all stronger ones, but a weaker
        // candidate might still work. u128 leaves room for max + 1.
        let mut lo = match mode {
            "ule" => max - first,
            "uge" => first,
            _ => 0,
        } as u128;
        if matches!(mode, "ule" | "uge") {
            lo += 1;
        }
        let mut hi = if mode == "nonzero" {
            1
        } else {
            max as u128 + 1
        };
        let mut try_zero = lo == 0;
        while lo < hi {
            let mid = if try_zero { 0 } else { (lo + hi) / 2 };
            try_zero = false;
            let k = mid as u64;
            let bound = match mode {
                "ule" => max - k,
                "nonzero" => 1,
                _ => k,
            };
            let n = lit(bound);
            let guard = match mode {
                "ule" | "uge" => format!("(bv{mode} {a} {n})"),
                "nonzero" => format!("(distinct {a} {})", lit(0)),
                "rel_ult" | "rel_ule" => {
                    let cmp = &mode[4..];
                    if k == 0 {
                        format!("(bv{cmp} {a} {b})")
                    } else {
                        let sum = format!("(bvadd {a} {n})");
                        format!("(and (bvuge {sum} {a}) (bv{cmp} {sum} {b}))")
                    }
                }
                "no_uadd_ovf" => {
                    let sum = format!("(bvadd {a} {b})");
                    let safe = format!("(bvuge {sum} {a})");
                    if k == 0 {
                        safe
                    } else {
                        format!("(and {safe} (bvule {sum} {}))", lit(max - k))
                    }
                }
                _ => unreachable!(),
            };
            let g = p.formula(&guard)?;
            if let Some(cex) = p.probe(&[g, bad], |s| s.eval_bv_u64_from_sat(&x))? {
                let skip = match mode {
                    "ule" => max - cex,
                    "uge" => cex,
                    _ => k,
                };
                lo = mid.max(skip as u128) + 1;
            } else {
                hi = mid;
                if p.sat(&[g])? {
                    out.status = "proved";
                    out.non_vacuous = true;
                    out.guard_smt2 = Some(guard);
                    out.bound = Some(bound);
                    out.bound_hex = Some(n);
                }
            }
        }
        Ok(())
    })();
    match result {
        Err(Stop::Invalid(e)) => return Err(e),
        Err(Stop::Unknown(e)) => {
            out.status = if out.non_vacuous {
                "proved_partial"
            } else {
                "unknown"
            };
            out.exact = false;
            out.reason = Some(e);
        }
        Ok(()) => {}
    }
    out.sat_queries = p.queries;
    out.elapsed_us = p.start.elapsed().as_micros();
    Ok(out)
}

#[derive(Debug, Clone)]
pub struct PhiVar {
    pub name: String,
    pub next_name: String,
    pub width: usize,
}

#[derive(Debug, Clone, Default)]
pub struct AbduceInvariantRequest {
    pub base_smt2: String,
    pub init_smt2: String,
    pub step_smt2: String,
    /// Empty means the transition already includes its enabling condition.
    pub exit_smt2: String,
    pub bad_smt2: String,
    pub phi_vars: Vec<PhiVar>,
    pub candidate_preds: Vec<String>,
    pub timeout_ms: u64,
}

#[derive(Debug, Clone)]
pub struct AbduceInvariantResult {
    pub status: &'static str,
    pub invariant_smt2: Option<String>,
    pub predicates: Vec<String>,
    pub non_vacuous: bool,
    pub rounds: usize,
    pub sat_queries: usize,
    pub elapsed_us: u128,
    pub reason: Option<String>,
}

struct Predicate {
    text: String,
    now: Signal,
    next: Signal,
}

// Validate free state references. SMT-LIB let bindings are simultaneous,
// so right-hand sides are evaluated outside the new scope.
pub(super) fn reject_free(node: &Sexp<'_>, forbidden: &HashSet<&str>, bound: &mut Vec<String>) -> Proof<()> {
    if let Some(name) = node.sym() {
        if forbidden.contains(name) && !bound.iter().any(|b| b == name) {
            return Err(Stop::Invalid(format!(
                "unexpected state reference '{name}'"
            )));
        }
    } else if let Some(items) = node.as_list() {
        if items.len() == 3 && items[0].sym() == Some("let") {
            let bindings = items[1]
                .as_list()
                .ok_or_else(|| "expected let bindings".to_string())?;
            let mut names = Vec::new();
            for pair in bindings {
                let pair = pair
                    .as_list()
                    .filter(|p| p.len() == 2)
                    .ok_or_else(|| "invalid let binding".to_string())?;
                reject_free(&pair[1], forbidden, bound)?;
                names.push(
                    pair[0]
                        .sym()
                        .ok_or_else(|| "invalid binding name".to_string())?
                        .to_owned(),
                );
            }
            let old = bound.len();
            bound.extend(names);
            reject_free(&items[2], forbidden, bound)?;
            bound.truncate(old);
        } else {
            for child in items.iter().skip(1) {
                reject_free(child, forbidden, bound)?;
            }
        }
    }
    Ok(())
}

impl AbduceInvariantRequest {
    pub(super) fn expanded_base_smt2(&self) -> Result<String, String> {
        match self.base() {
            Ok(s) => Ok(s),
            Err(Stop::Invalid(e) | Stop::Unknown(e)) => Err(e),
        }
    }

    // Base assumptions must be loop constants. A state-dependent assumption
    // at level zero could silently rule out reachable states on the next step.
    fn base(&self) -> Proof<String> {
        if self.phi_vars.is_empty() {
            return Err(Stop::Invalid("missing phi_vars".into()));
        }
        let mut state = HashSet::new();
        for v in &self.phi_vars {
            if !(1..=4096).contains(&v.width) {
                return Err(Stop::Invalid("expected phi width 1..=4096".into()));
            }
            for name in [&v.name, &v.next_name] {
                symbol(name)?;
                if !state.insert(name.as_str()) {
                    return Err(Stop::Invalid(format!("duplicate state name '{name}'")));
                }
            }
        }
        let commands = parse_commands(&self.base_smt2)?;
        let mut declared = HashSet::new();
        for cmd in &commands {
            let Some(items) = cmd.as_list() else { continue };
            match items.first().and_then(Sexp::sym) {
                Some("declare-const" | "declare-fun") => {
                    if let Some(n) = items.get(1).and_then(Sexp::sym) {
                        declared.insert(n);
                    }
                }
                Some("assert") if items.len() == 2 => reject_free(&items[1], &state, &mut vec![])?,
                Some("define-fun") if items.len() == 5 => {
                    let mut bound = items[2]
                        .as_list()
                        .unwrap_or_default()
                        .iter()
                        .filter_map(|a| a.as_list()?.first()?.sym().map(str::to_owned))
                        .collect();
                    reject_free(&items[4], &state, &mut bound)?;
                }
                _ => {}
            }
        }
        let mut base = String::new();
        for v in &self.phi_vars {
            for name in [&v.name, &v.next_name] {
                if !declared.contains(name.as_str()) {
                    base.push_str(&format!(
                        "(declare-const {} (_ BitVec {}))\n",
                        symbol(name)?,
                        v.width
                    ));
                }
            }
        }
        base.push_str(&self.base_smt2);
        Ok(base)
    }

    fn candidates(&self, p: &mut ProofSession, base: &str) -> Proof<Vec<String>> {
        let mut pool = Vec::new();
        let state: HashSet<_> = self
            .phi_vars
            .iter()
            .flat_map(|s| [&s.name, &s.next_name])
            .collect();
        for (i, v) in self.phi_vars.iter().enumerate() {
            p.remaining()?;
            let a = symbol(&v.name)?;
            let zero = format!("(_ bv0 {})", v.width);
            pool.push(format!("(distinct {a} {zero})"));
            pool.push(format!("(bvsge {a} {zero})"));
            for other in &self.phi_vars[..i] {
                if other.width != v.width {
                    continue;
                }
                let b = symbol(&other.name)?;
                for op in ["bvule", "bvult", "bvuge", "bvugt"] {
                    pool.push(format!("({op} {b} {a})"));
                }
                pool.push(format!("(bvuge (bvadd {b} {a}) {b})"));
            }
            // A read-only limit (e.g. n in i < n) need not have a phi node.
            for (name, value) in &p.sess.ctx.declared {
                if matches!(value, TermVal::Bv(b) if b.width() == v.width) && !state.contains(name)
                {
                    let b = symbol(name)?;
                    pool.push(format!("(bvule {a} {b})"));
                    pool.push(format!("(bvuge {a} {b})"));
                }
            }
            // Mine scalars for single-counter loops. Relational loops use
            // pairwise templates and can supply scalar bounds explicitly.
            if self.phi_vars.len() == 1 && v.width <= 64 {
                for mode in ["ule", "uge"] {
                    let r =
                        abduce_interval_guard(base, &self.bad_smt2, &v.name, mode, p.remaining()?)?;
                    p.queries += r.sat_queries;
                    if r.non_vacuous
                        && r.status == "proved"
                        && let Some(g) = r.guard_smt2
                    {
                        pool.push(g);
                    }
                }
            }
        }
        Ok(pool)
    }
}

/// Infer an inductive conjunction by Houdini elimination. A failed search
/// says nothing about reachability of a particular bad state.
pub fn abduce_invariant(req: &AbduceInvariantRequest) -> Result<AbduceInvariantResult, String> {
    let mut p = ProofSession::new(req.timeout_ms)?;
    let mut out = AbduceInvariantResult {
        status: "unknown",
        invariant_smt2: None,
        predicates: Vec::new(),
        non_vacuous: false,
        rounds: 0,
        sat_queries: 0,
        elapsed_us: 0,
        reason: None,
    };
    let result = (|| -> Proof<()> {
        let base = req.base()?;
        p.load(&base)?;
        let mut rename = HashMap::new();
        let mut next_names = HashSet::new();
        for v in &req.phi_vars {
            let next = p.bv(&v.next_name)?;
            if next.width() != v.width || p.bv(&v.name)?.width() != v.width {
                return Err(Stop::Invalid(format!("width mismatch for '{}'", v.name)));
            }
            next_names.insert(v.next_name.as_str());
            rename.insert(v.name.clone(), TermVal::Bv(next));
        }
        let current = |p: &mut ProofSession, text: &str| -> Proof<Signal> {
            let nodes = parse_commands(text)?;
            for node in &nodes {
                reject_free(node, &next_names, &mut vec![])?;
            }
            p.terms(&nodes)
        };
        let init = current(&mut p, &req.init_smt2)?;
        if !p.sat(&[init])? {
            out.status = "vacuous";
            return Ok(());
        }
        out.non_vacuous = true;
        let step = p.formula(&req.step_smt2)?;
        let exit = if req.exit_smt2.trim().is_empty() {
            Signal::FALSE
        } else {
            current(&mut p, &req.exit_smt2)?
        };
        let bad = current(&mut p, &req.bad_smt2)?;
        let mut active = Vec::new();
        let mut seen = HashSet::new();
        let generated = req.candidates(&mut p, &base)?;
        for text in req.candidate_preds.iter().chain(&generated) {
            p.remaining()?;
            let nodes = parse_commands(text)?;
            if nodes.len() != 1 {
                return Err(Stop::Invalid(
                    "one Boolean term per candidate required".into(),
                ));
            }
            let expr = match nodes[0].as_list() {
                Some([head, body]) if head.sym() == Some("assert") => body,
                _ => &nodes[0],
            };
            reject_free(expr, &next_names, &mut vec![])?;
            let text = owned_sexp_to_smt2(&OwnedSexp::from_sexp(expr));
            if !seen.insert(text.clone()) {
                continue;
            }
            let terms = std::slice::from_ref(expr);
            let now = p.terms(terms)?;
            if p.sat(&[init, now.inv()])? {
                continue;
            }
            // Simultaneous substitution on resolved symbols, below inner
            // let bindings. No string replacement or variable capture.
            p.sess.ctx.scopes.push(rename.clone());
            let next = p.terms(terms);
            p.sess.ctx.scopes.pop();
            active.push(Predicate {
                text,
                now,
                next: next?,
            });
        }
        let invariant = loop {
            let now = p.and(active.iter().map(|c| c.now));
            // For an empty pool, explicitly discharge true => true without
            // counting it as an elimination round.
            if !active.is_empty() {
                out.rounds += 1;
            }
            // Keep the whole current-state hypothesis in every probe.
            // For a small remaining set of wide predicates, checking
            // pairs of conclusions avoids a costly disjunction of
            // arithmetic failures. The round succeeds only if *every*
            // group holds. A witness restarts elimination on the weaker
            // hypothesis. Certification still proves the full conjunction.
            let split = (3..=8).contains(&active.len())
                && req.phi_vars.iter().any(|v| v.width >= 32)
                && p.sess.ctx.ack_sites.is_empty();
            let mut check = |group: &[Predicate]| {
                let next = p.and(group.iter().map(|c| c.next));
                p.probe(&[now, exit.inv(), step, next.inv()], |s| {
                    s.ctx.eval_all_nodes_from_sat()
                })
            };
            let witness = if split {
                let mut found = None;
                for group in active.chunks(2) {
                    found = check(group)?;
                    if found.is_some() {
                        break;
                    }
                }
                found
            } else {
                check(&active)?
            };
            let Some(model) = witness else { break now };
            let old = active.len();
            active.retain(|c| model[c.next.node()] ^ c.next.is_inv());
            if active.len() == old {
                return Err(Stop::Unknown("inconsistent transition model".into()));
            }
        };
        // Check the complete conjunction, including the empty (true) case.
        if p.sat(&[init, invariant.inv()])? {
            return Err(Stop::Unknown("initiation recheck failed".into()));
        }
        if p.sat(&[invariant, bad])? {
            out.status = "failed";
            out.reason = Some("remaining predicates do not imply safety".into());
            return Ok(());
        }
        out.predicates = active.into_iter().map(|c| c.text).collect();
        out.invariant_smt2 = Some(match &out.predicates[..] {
            [] => "true".into(),
            [one] => one.clone(),
            ps => format!("(and {})", ps.join(" ")),
        });
        out.status = "proved";
        Ok(())
    })();
    match result {
        Err(Stop::Invalid(e)) => return Err(e),
        Err(Stop::Unknown(e)) => out.reason = Some(e),
        Ok(()) => {}
    }
    out.sat_queries = p.queries;
    out.elapsed_us = p.start.elapsed().as_micros();
    Ok(out)
}
