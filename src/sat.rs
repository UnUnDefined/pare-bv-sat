//! High-speed incremental CDCL SAT solver in pure Rust.
//!
//! Features:
//! - Flat u32 literals and contiguous clause literal pool (cache-friendly).
//! - 2-watched literals with blocking literals + inline zero-allocation binary clauses.
//! - 1-UIP conflict analysis with recursive self-subsuming clause minimization.
//! - EVSIDS branching heuristic with an intrusive binary max-heap.
//! - Phase saving, Luby restarts, and LBD-based clause database reduction.
//! - Full incremental solving (`solve_with_assumptions`) and optional RUP/DRAT proof logging.

use crate::drat::{DratProof, ProofStep};
use crate::lrat::LratState;

/// Compact literal: `var = raw >> 1`, `is_neg = (raw & 1) != 0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Lit(pub u32);

impl Lit {
    #[inline]
    pub const fn pos(var: usize) -> Self {
        Lit((var as u32) << 1)
    }

    #[inline]
    pub const fn neg_var(var: usize) -> Self {
        Lit(((var as u32) << 1) | 1)
    }

    #[inline]
    pub const fn var(self) -> usize {
        (self.0 >> 1) as usize
    }

    #[inline]
    pub const fn is_neg(self) -> bool {
        (self.0 & 1) != 0
    }

    #[inline]
    pub const fn neg(self) -> Self {
        Lit(self.0 ^ 1)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SolveStatus {
    Sat,
    Unsat,
    Unknown,
}

/// Outcome of a conflict-budgeted assumption check (`prove_clause_lrat`) for certified FRAIG.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProveClauseOutcome {
    /// Target clause (or a stronger subclause/unit) was proved & permanently attached with LRAT hints.
    Proved,
    /// Target clause was already implied at level 0 or tautological.
    AlreadyImplied,
    /// Empty clause `[]` was legally derived and logged to LRAT (global UNSAT!).
    GlobalUnsat,
    /// Found a complete satisfying assignment of all clauses (global SAT!).
    GlobalSat,
    /// Hit conflict budget or wall-clock deadline (valid learned clauses preserved, solver clean at level 0).
    Unknown,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct SolveStats {
    pub conflicts: u64,
    pub decisions: u64,
    pub propagations: u64,
    pub restarts: u64,
    pub learnt_clauses: u64,
}

const BINARY_CREF: u32 = u32::MAX;
const WATCH_BINARY_BIT: u32 = 1 << 31;
const REASON_DECISION: u32 = u32::MAX;
const REASON_BINARY_BIT: u32 = 1 << 31;

#[derive(Debug, Clone, Copy)]
struct Watch {
    blocker: Lit,
    cref: u32,
}

#[derive(Debug, Clone)]
struct Clause {
    start: u32,
    len: u32,
    lbd: u32,
    activity: f32,
    learned: bool,
    deleted: bool,
}

#[derive(Debug, Clone, Copy)]
enum Conflict {
    Binary(Lit, Lit),
    Clause(u32),
}

/// Intrusive binary max-heap for EVSIDS variable selection.
#[derive(Debug, Clone, Default)]
struct VarHeap {
    heap: Vec<usize>,
    pos: Vec<u32>,
}

const NOT_IN_HEAP: u32 = u32::MAX;

impl VarHeap {
    fn ensure_var(&mut self, var: usize) {
        if var >= self.pos.len() {
            self.pos.resize(var + 1, NOT_IN_HEAP);
        }
    }

    #[inline]
    fn in_heap(&self, var: usize) -> bool {
        self.pos[var] != NOT_IN_HEAP
    }

    fn insert(&mut self, var: usize, activity: &[f64]) {
        self.ensure_var(var);
        if self.in_heap(var) {
            return;
        }
        let idx = self.heap.len();
        self.heap.push(var);
        self.pos[var] = idx as u32;
        self.sift_up(idx, activity);
    }

    fn bump(&mut self, var: usize, activity: &[f64]) {
        let p = self.pos[var];
        if p != NOT_IN_HEAP {
            self.sift_up(p as usize, activity);
        }
    }

    fn pop(&mut self, activity: &[f64]) -> Option<usize> {
        let top = *self.heap.first()?;
        let last = self.heap.pop().unwrap();
        self.pos[top] = NOT_IN_HEAP;
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.pos[last] = 0;
            self.sift_down(0, activity);
        }
        Some(top)
    }

    fn sift_up(&mut self, mut idx: usize, activity: &[f64]) {
        let v = self.heap[idx];
        let act = activity[v];
        while idx > 0 {
            let parent = (idx - 1) >> 1;
            let pv = self.heap[parent];
            if act <= activity[pv] {
                break;
            }
            self.heap[idx] = pv;
            self.pos[pv] = idx as u32;
            idx = parent;
        }
        self.heap[idx] = v;
        self.pos[v] = idx as u32;
    }

    fn sift_down(&mut self, mut idx: usize, activity: &[f64]) {
        let v = self.heap[idx];
        let act = activity[v];
        let len = self.heap.len();
        loop {
            let left = (idx << 1) + 1;
            if left >= len {
                break;
            }
            let right = left + 1;
            let mut best = left;
            let mut best_v = self.heap[left];
            if right < len {
                let rv = self.heap[right];
                if activity[rv] > activity[best_v] {
                    best = right;
                    best_v = rv;
                }
            }
            if activity[best_v] <= act {
                break;
            }
            self.heap[idx] = best_v;
            self.pos[best_v] = idx as u32;
            idx = best;
        }
        self.heap[idx] = v;
        self.pos[v] = idx as u32;
    }
}

pub struct SatSolver {
    ok: bool,
    num_vars: usize,

    // Per-variable state
    assigns: Vec<i8>,
    level: Vec<u32>,
    reason: Vec<u32>,
    saved_phase: Vec<bool>,
    best_phase: Vec<bool>,
    activity: Vec<f64>,
    seen: Vec<u32>,
    seen_stamp: u32,
    level_mark: Vec<u32>,
    level_stamp: u32,
    heap: VarHeap,

    // Trail
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,
    best_trail_len: usize,

    // Clause database
    lit_pool: Vec<Lit>,
    clauses: Vec<Clause>,
    watches: Vec<Vec<Watch>>,
    num_learnts_active: usize,
    max_learnts: f64,

    // Activity decay & Glucose LBD EMAs / Rephasing
    var_inc: f64,
    var_decay: f64,
    cla_inc: f32,
    cla_decay: f32,
    lbd_fast_ema: f64,
    lbd_slow_ema: f64,
    rephase_count: u64,

    // Scratch buffers for analysis (zero per-conflict allocation)
    learnt_buf: Vec<Lit>,
    analyze_stack: Vec<usize>,
    min_temp: Vec<usize>,
    orig_clauses_record: Option<Vec<Vec<Lit>>>,
    proof: Option<DratProof>,
    lrat: Option<LratState>,

    pub stats: SolveStats,
}

impl SatSolver {
    pub fn new() -> Self {
        Self::with_capacity(0, 0)
    }

    pub fn with_capacity(num_vars_hint: usize, num_clauses_hint: usize) -> Self {
        Self {
            ok: true,
            num_vars: 0,
            assigns: Vec::with_capacity(num_vars_hint),
            level: Vec::with_capacity(num_vars_hint),
            reason: Vec::with_capacity(num_vars_hint),
            saved_phase: Vec::with_capacity(num_vars_hint),
            best_phase: Vec::with_capacity(num_vars_hint),
            activity: Vec::with_capacity(num_vars_hint),
            seen: Vec::with_capacity(num_vars_hint),
            seen_stamp: 0,
            level_mark: Vec::with_capacity(64),
            level_stamp: 0,
            heap: VarHeap {
                heap: Vec::with_capacity(num_vars_hint),
                pos: Vec::with_capacity(num_vars_hint),
            },
            trail: Vec::with_capacity(num_vars_hint),
            trail_lim: Vec::with_capacity(64),
            qhead: 0,
            best_trail_len: 0,
            lit_pool: Vec::with_capacity(num_clauses_hint * 3),
            clauses: Vec::with_capacity(num_clauses_hint),
            watches: Vec::with_capacity(num_vars_hint * 2),
            num_learnts_active: 0,
            max_learnts: 2000.0,
            var_inc: 1.0,
            var_decay: 0.95,
            cla_inc: 1.0,
            cla_decay: 0.999,
            lbd_fast_ema: 0.0,
            lbd_slow_ema: 0.0,
            rephase_count: 0,
            learnt_buf: Vec::with_capacity(64),
            analyze_stack: Vec::with_capacity(64),
            min_temp: Vec::with_capacity(64),
            orig_clauses_record: None,
            proof: None,
            lrat: None,
            stats: SolveStats::default(),
        }
    }

    /// Enable RUP/DRAT proof logging and original clause recording for independent verification.
    pub fn enable_proof_logging(&mut self) {
        if self.proof.is_none() {
            self.proof = Some(DratProof::default());
            self.orig_clauses_record = Some(Vec::new());
        }
    }

    pub fn take_proof(&mut self) -> Option<(Vec<Vec<Lit>>, DratProof)> {
        match (self.orig_clauses_record.take(), self.proof.take()) {
            (Some(orig), Some(proof)) => Some((orig, proof)),
            _ => None,
        }
    }

    /// Enable native streaming binary LRAT proof logging (`EVIS-CERT-v1`).
    /// Must be called after creating variables and before calling `add_orig_clause_lrat`.
    pub fn enable_lrat(&mut self, num_orig_clauses: u64, max_bytes: usize) {
        let mut st = LratState::new(self.num_vars, num_orig_clauses, max_bytes);
        st.clause_ids.reserve(num_orig_clauses as usize);
        self.lrat = Some(st);
    }

    /// Pre-allocate `n` variables in one bulk pass (zero per-var heap resizing).
    pub fn reserve_vars(&mut self, n: usize) {
        let start = self.num_vars;
        self.num_vars += n;
        self.assigns.resize(self.num_vars, 0);
        self.level.resize(self.num_vars, 0);
        self.reason.resize(self.num_vars, REASON_DECISION);
        self.saved_phase.resize(self.num_vars, false);
        self.best_phase.resize(self.num_vars, false);
        self.activity.resize(self.num_vars, 0.0);
        self.seen.resize(self.num_vars, 0);
        self.level_mark.resize(self.num_vars.max(self.level_mark.len()), 0);
        self.watches.resize_with(self.num_vars * 2, Vec::new);
        self.heap.pos.resize(self.num_vars, NOT_IN_HEAP);
        for v in start..self.num_vars {
            let idx = self.heap.heap.len();
            self.heap.heap.push(v);
            self.heap.pos[v] = idx as u32;
        }
        if let Some(ref mut lrat) = self.lrat {
            for _ in 0..n {
                lrat.on_new_var();
            }
        }
    }

    pub fn lrat_state(&self) -> Option<&LratState> {
        self.lrat.as_ref()
    }

    pub fn take_lrat(&mut self) -> Option<LratState> {
        self.lrat.take()
    }

    /// Add an original clause with explicit 1-based LRAT ID `cid` (used only when LRAT is enabled).
    pub fn add_orig_clause_lrat(&mut self, cid: u64, lits: &[Lit]) -> bool {
        debug_assert!(self.lrat.is_some());
        if self.decision_level() != 0 {
            self.cancel_until(0);
        }
        if !self.ok {
            return false;
        }

        // Fast zero-allocation path for short clauses (<= 4 literals: 100% of canonical Tseitin CNF).
        if lits.len() <= 4 {
            let mut buf = [Lit(0); 4];
            let mut n = 0usize;
            let mut l0_hints = [0u64; 5];
            let mut nh = 0usize;
            let mut l0_stamp = 0u32;

            for &lit in lits {
                debug_assert!(lit.var() < self.num_vars);
                let val = self.lit_val(lit);
                if val == 1 {
                    return true;
                }
                if val == -1 {
                    let v = lit.var();
                    let uid = self.lrat_ensure_l0_unit(v);
                    let lrat = self.lrat.as_mut().unwrap();
                    if l0_stamp == 0 {
                        l0_stamp = lrat.next_l0_stamp();
                    }
                    if lrat.l0_seen[v] != l0_stamp {
                        lrat.l0_seen[v] = l0_stamp;
                        l0_hints[nh] = uid;
                        nh += 1;
                    }
                    continue;
                }
                buf[n] = lit;
                n += 1;
            }
            for i in 1..n {
                let key = buf[i];
                let mut j = i;
                while j > 0 && buf[j - 1] > key {
                    buf[j] = buf[j - 1];
                    j -= 1;
                }
                buf[j] = key;
            }
            let mut u = 0usize;
            for i in 0..n {
                if u > 0 {
                    if buf[i] == buf[u - 1] {
                        continue;
                    }
                    if buf[i] == buf[u - 1].neg() {
                        return true;
                    }
                }
                buf[u] = buf[i];
                u += 1;
            }
            return match u {
                0 => {
                    l0_hints[nh] = cid;
                    nh += 1;
                    self.lrat.as_mut().unwrap().log_add(&[], &l0_hints[..nh]);
                    self.ok = false;
                    false
                }
                1 => {
                    let unit = buf[0];
                    let eff_id = if nh == 0 && lits.len() == 1 {
                        cid
                    } else {
                        l0_hints[nh] = cid;
                        nh += 1;
                        self.lrat.as_mut().unwrap().log_add(&[unit], &l0_hints[..nh])
                    };
                    self.lrat.as_mut().unwrap().unit_id[unit.var()] = eff_id;
                    self.enqueue(unit, REASON_DECISION);
                    if self.propagate().is_some() {
                        self.ok = false;
                        return false;
                    }
                    true
                }
                _ => {
                    let eff_id = if nh == 0 && u == lits.len() {
                        cid
                    } else {
                        l0_hints[nh] = cid;
                        nh += 1;
                        self.lrat.as_mut().unwrap().log_add(&buf[..u], &l0_hints[..nh])
                    };
                    let cref = self.attach_clause(&buf[..u], false, 0);
                    let lrat = self.lrat.as_mut().unwrap();
                    debug_assert_eq!(lrat.clause_ids.len(), cref as usize);
                    lrat.clause_ids.push(eff_id);
                    true
                }
            };
        }

        // General path for > 4 literals.
        let mut clean: Vec<Lit> = Vec::with_capacity(lits.len());
        let mut l0_hints: Vec<u64> = Vec::new();
        let l0_stamp = self.lrat.as_mut().unwrap().next_l0_stamp();

        for &lit in lits {
            debug_assert!(lit.var() < self.num_vars);
            let val = self.lit_val(lit);
            if val == 1 {
                return true; // Satisfied at level 0.
            }
            if val == -1 {
                let v = lit.var();
                let uid = self.lrat_ensure_l0_unit(v);
                let lrat = self.lrat.as_mut().unwrap();
                if lrat.l0_seen[v] != l0_stamp {
                    lrat.l0_seen[v] = l0_stamp;
                    l0_hints.push(uid);
                }
                continue;
            }
            clean.push(lit);
        }

        clean.sort_unstable();
        clean.dedup();
        for w in clean.windows(2) {
            if w[0] == w[1].neg() {
                return true; // Tautology.
            }
        }

        match clean.len() {
            0 => {
                l0_hints.push(cid);
                self.lrat.as_mut().unwrap().log_add(&[], &l0_hints);
                self.ok = false;
                false
            }
            1 => {
                let u = clean[0];
                let eff_id = if l0_hints.is_empty() && lits.len() == 1 {
                    cid
                } else {
                    l0_hints.push(cid);
                    self.lrat.as_mut().unwrap().log_add(&[u], &l0_hints)
                };
                self.lrat.as_mut().unwrap().unit_id[u.var()] = eff_id;
                self.enqueue(u, REASON_DECISION);
                if self.propagate().is_some() {
                    self.ok = false;
                    return false;
                }
                true
            }
            _ => {
                let eff_id = if l0_hints.is_empty() && clean.len() == lits.len() {
                    cid
                } else {
                    l0_hints.push(cid);
                    self.lrat.as_mut().unwrap().log_add(&clean, &l0_hints)
                };
                let cref = self.attach_clause(&clean, false, 0);
                let lrat = self.lrat.as_mut().unwrap();
                debug_assert_eq!(lrat.clause_ids.len(), cref as usize);
                lrat.clause_ids.push(eff_id);
                true
            }
        }
    }

    pub fn num_vars(&self) -> usize {
        self.num_vars
    }

    pub fn new_var(&mut self) -> usize {
        let v = self.num_vars;
        self.num_vars += 1;
        self.assigns.push(0);
        self.level.push(0);
        self.reason.push(REASON_DECISION);
        self.saved_phase.push(false);
        self.best_phase.push(false);
        self.activity.push(0.0);
        self.seen.push(0);
        self.level_mark.push(0);
        self.watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.heap.insert(v, &self.activity);
        if let Some(ref mut lrat) = self.lrat {
            lrat.on_new_var();
        }
        v
    }

    #[inline]
    pub fn lit_val(&self, lit: Lit) -> i8 {
        let v = self.assigns[lit.var()];
        if lit.is_neg() { -v } else { v }
    }

    #[inline]
    pub fn model_value(&self, var: usize) -> bool {
        self.assigns[var] == 1
    }

    #[inline]
    pub fn is_unassigned(&self, var: usize) -> bool {
        self.assigns[var] == 0
    }

    /// Backtrack cleanly to decision level 0 (e.g. after inspecting a CEGAR counterexample).
    pub fn reset_to_level0(&mut self) {
        self.cancel_until(0);
    }

    /// Probe a specific list of variables at level 0 for 1-step failed literals (LRAT-sound).
    /// Returns `false` if root-level UNSAT is derived.
    pub fn probe_failed_vars(&mut self, vars: &[usize]) -> bool {
        if self.decision_level() != 0 {
            self.cancel_until(0);
        }
        if !self.ok {
            return false;
        }
        for &v in vars {
            if v >= self.num_vars || self.assigns[v] != 0 {
                continue;
            }
            for sign in [true, false] {
                if self.assigns[v] != 0 {
                    break;
                }
                let probe_lit = if sign { Lit::pos(v) } else { Lit::neg_var(v) };
                self.new_decision_level();
                self.enqueue(probe_lit, REASON_DECISION);
                let conflict = self.propagate();
                let lrat_forced_id = if let (Some(Conflict::Clause(ccref)), true) =
                    (conflict, self.lrat.is_some())
                {
                    self.lrat_log_failed_lit(probe_lit, ccref)
                } else {
                    0
                };
                self.cancel_until(0);
                if conflict.is_some() {
                    let forced = probe_lit.neg();
                    if let Some(ref mut p) = self.proof {
                        p.steps.push(ProofStep::Add(vec![forced]));
                    }
                    if self.lit_val(forced) == -1 {
                        if self.lrat.is_some() {
                            let existing = self.lrat_ensure_l0_unit(forced.var());
                            self.lrat.as_mut().unwrap().log_add(&[], &[existing, lrat_forced_id]);
                        }
                        self.ok = false;
                        return false;
                    }
                    if self.lit_val(forced) == 0 {
                        if let Some(ref mut lrat) = self.lrat {
                            lrat.unit_id[forced.var()] = lrat_forced_id;
                        }
                        self.enqueue(forced, REASON_DECISION);
                        if self.propagate().is_some() {
                            self.ok = false;
                            return false;
                        }
                    }
                }
            }
        }
        true
    }

    /// Strongly prioritize branching on a small set of primary input variables (e.g. `<= 12`
    /// unassigned inputs) in **MSB-first** order (`vars.last()` highest priority) so barrel
    /// shifters and byte-lane trees collapse half the circuit at every upper decision level.
    pub fn prioritize_small_inputs(&mut self, vars: &[usize]) {
        for (i, &v) in vars.iter().enumerate() {
            if v < self.num_vars && self.assigns[v] == 0 {
                self.activity[v] = 1e30 + ((i + 1) as f64) * 1e24;
                self.heap.bump(v, &self.activity);
            }
        }
    }

    #[inline]
    fn decision_level(&self) -> u32 {
        self.trail_lim.len() as u32
    }

    #[inline]
    fn new_decision_level(&mut self) {
        self.trail_lim.push(self.trail.len());
    }

    #[inline]
    fn enqueue(&mut self, lit: Lit, reason: u32) {
        let v = lit.var();
        debug_assert_eq!(self.assigns[v], 0);
        self.assigns[v] = if lit.is_neg() { -1 } else { 1 };
        self.level[v] = self.decision_level();
        self.reason[v] = reason;
        self.trail.push(lit);
        if let Some(ref mut lrat) = self.lrat {
            lrat.trail_pos[v] = (self.trail.len() - 1) as u32;
        }
    }

    fn cancel_until(&mut self, target_level: u32) {
        if self.decision_level() <= target_level {
            return;
        }
        let target_len = self.trail_lim[target_level as usize];
        for i in (target_len..self.trail.len()).rev() {
            let lit = self.trail[i];
            let v = lit.var();
            self.saved_phase[v] = !lit.is_neg();
            self.assigns[v] = 0;
            self.reason[v] = REASON_DECISION;
            self.heap.insert(v, &self.activity);
        }
        self.trail.truncate(target_len);
        self.trail_lim.truncate(target_level as usize);
        self.qhead = self.trail.len();
    }

    /// Add a permanent clause to the solver. Always called at decision level 0.
    pub fn add_clause(&mut self, lits: &[Lit]) -> bool {
        if self.decision_level() != 0 {
            self.cancel_until(0);
        }
        if let Some(ref mut orig) = self.orig_clauses_record {
            orig.push(lits.to_vec());
        }
        if !self.ok {
            return false;
        }

        // Fast zero-allocation path for short clauses (<= 4 literals: 100% of Tseitin CNF).
        if lits.len() <= 4 {
            let mut buf = [Lit(0); 4];
            let mut n = 0usize;
            for &lit in lits {
                debug_assert!(lit.var() < self.num_vars);
                let val = self.lit_val(lit);
                if val == 1 {
                    return true;
                }
                if val == -1 {
                    continue;
                }
                buf[n] = lit;
                n += 1;
            }
            // Insertion sort on <= 4 elements + dedup + tautology check.
            for i in 1..n {
                let key = buf[i];
                let mut j = i;
                while j > 0 && buf[j - 1] > key {
                    buf[j] = buf[j - 1];
                    j -= 1;
                }
                buf[j] = key;
            }
            let mut u = 0usize;
            for i in 0..n {
                if u > 0 {
                    if buf[i] == buf[u - 1] {
                        continue;
                    }
                    if buf[i] == buf[u - 1].neg() {
                        return true;
                    }
                }
                buf[u] = buf[i];
                u += 1;
            }
            return match u {
                0 => {
                    if let Some(ref mut p) = self.proof {
                        p.steps.push(ProofStep::Add(Vec::new()));
                    }
                    self.ok = false;
                    false
                }
                1 => {
                    self.enqueue(buf[0], REASON_DECISION);
                    if self.propagate().is_some() {
                        if let Some(ref mut p) = self.proof {
                            p.steps.push(ProofStep::Add(Vec::new()));
                        }
                        self.ok = false;
                        return false;
                    }
                    true
                }
                2 => {
                    let a = buf[0];
                    let b = buf[1];
                    self.watches[a.0 as usize].push(Watch {
                        blocker: b,
                        cref: BINARY_CREF,
                    });
                    self.watches[b.0 as usize].push(Watch {
                        blocker: a,
                        cref: BINARY_CREF,
                    });
                    true
                }
                _ => {
                    self.attach_clause(&buf[..u], false, 0);
                    true
                }
            };
        }

        // Simplify against level-0 assignments and deduplicate.
        let mut clean: Vec<Lit> = Vec::with_capacity(lits.len());
        for &lit in lits {
            debug_assert!(lit.var() < self.num_vars);
            let val = self.lit_val(lit);
            if val == 1 {
                return true; // Already satisfied at level 0.
            }
            if val == -1 {
                continue; // Falsified at level 0.
            }
            clean.push(lit);
        }
        clean.sort_unstable();
        clean.dedup();
        for w in clean.windows(2) {
            if w[0] == w[1].neg() {
                return true; // Tautology.
            }
        }

        match clean.len() {
            0 => {
                if let Some(ref mut p) = self.proof {
                    p.steps.push(ProofStep::Add(Vec::new()));
                }
                self.ok = false;
                false
            }
            1 => {
                self.enqueue(clean[0], REASON_DECISION);
                if self.propagate().is_some() {
                    if let Some(ref mut p) = self.proof {
                        p.steps.push(ProofStep::Add(Vec::new()));
                    }
                    self.ok = false;
                    return false;
                }
                true
            }
            2 => {
                let a = clean[0];
                let b = clean[1];
                self.watches[a.0 as usize].push(Watch {
                    blocker: b,
                    cref: BINARY_CREF,
                });
                self.watches[b.0 as usize].push(Watch {
                    blocker: a,
                    cref: BINARY_CREF,
                });
                true
            }
            _ => {
                self.attach_clause(&clean, false, 0);
                true
            }
        }
    }

    #[inline]
    pub fn add_unit(&mut self, a: Lit) -> bool {
        self.add_clause(&[a])
    }

    #[inline]
    pub fn add_binary(&mut self, a: Lit, b: Lit) -> bool {
        self.add_clause(&[a, b])
    }

    #[inline]
    pub fn add_ternary(&mut self, a: Lit, b: Lit, c: Lit) -> bool {
        self.add_clause(&[a, b, c])
    }

    fn attach_clause(&mut self, lits: &[Lit], learned: bool, lbd: u32) -> u32 {
        let start = self.lit_pool.len() as u32;
        self.lit_pool.extend_from_slice(lits);
        let cref = self.clauses.len() as u32;
        self.clauses.push(Clause {
            start,
            len: lits.len() as u32,
            lbd,
            activity: 0.0,
            learned,
            deleted: false,
        });
        let a = lits[0];
        let b = lits[1];
        let wcref = if lits.len() == 2 {
            cref | WATCH_BINARY_BIT
        } else {
            cref
        };
        self.watches[a.0 as usize].push(Watch { blocker: b, cref: wcref });
        self.watches[b.0 as usize].push(Watch { blocker: a, cref: wcref });
        if learned {
            self.num_learnts_active += 1;
        }
        cref
    }

    #[inline]
    fn var_bump(&mut self, var: usize) {
        self.activity[var] += self.var_inc;
        if self.activity[var] > 1e100 {
            for a in &mut self.activity {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
        self.heap.bump(var, &self.activity);
    }

    #[inline]
    fn var_decay_activity(&mut self) {
        self.var_inc /= self.var_decay;
    }

    #[inline]
    fn cla_bump(&mut self, cref: u32) {
        let cl = &mut self.clauses[cref as usize];
        if !cl.learned {
            return;
        }
        cl.activity += self.cla_inc;
        if cl.activity > 1e20 {
            for c in &mut self.clauses {
                if c.learned {
                    c.activity *= 1e-20;
                }
            }
            self.cla_inc *= 1e-20;
        }
    }

    #[inline]
    fn cla_decay_activity(&mut self) {
        self.cla_inc /= self.cla_decay;
    }

    fn propagate(&mut self) -> Option<Conflict> {
        let mut conflict = None;
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            self.stats.propagations += 1;

            let false_lit = p.neg();
            let widx = false_lit.0 as usize;

            // Take watch list temporarily to avoid borrow conflicts while mutating other watch lists.
            let mut ws = std::mem::take(&mut self.watches[widx]);
            let mut i = 0usize;
            let mut j = 0usize;
            let len = ws.len();

            while i < len {
                let w = ws[i];
                i += 1;

                // Blocking literal shortcut: skip RAM fetch of clause body!
                if self.lit_val(w.blocker) == 1 {
                    ws[j] = w;
                    j += 1;
                    continue;
                }

                if (w.cref & WATCH_BINARY_BIT) != 0 {
                    ws[j] = w;
                    j += 1;
                    let val = self.lit_val(w.blocker);
                    if w.cref == BINARY_CREF {
                        if val == -1 {
                            conflict = Some(Conflict::Binary(false_lit, w.blocker));
                            break;
                        } else if val == 0 {
                            let reason = REASON_BINARY_BIT | false_lit.0;
                            self.enqueue(w.blocker, reason);
                        }
                    } else {
                        let real_cref = w.cref & !WATCH_BINARY_BIT;
                        if val == -1 {
                            if self.lrat.is_some() && self.decision_level() == 0 {
                                self.lrat_log_l0_conflict(real_cref);
                            }
                            conflict = Some(Conflict::Clause(real_cref));
                            break;
                        } else if val == 0 {
                            self.enqueue(w.blocker, real_cref);
                        }
                    }
                    continue;
                }

                let cref = w.cref as usize;
                let cl = &self.clauses[cref];
                if cl.deleted {
                    continue; // Drop watch of deleted clause.
                }
                let start = cl.start as usize;
                let clen = cl.len as usize;

                // Ensure `false_lit` is at position 1.
                if self.lit_pool[start] == false_lit {
                    self.lit_pool.swap(start, start + 1);
                }
                let first = self.lit_pool[start];
                let new_w = Watch {
                    blocker: first,
                    cref: w.cref,
                };
                if first != w.blocker && self.lit_val(first) == 1 {
                    ws[j] = new_w;
                    j += 1;
                    continue;
                }

                // Look for a new watch literal among lits[2..clen].
                let mut found_replacement = false;
                for k in 2..clen {
                    let cand = self.lit_pool[start + k];
                    if self.lit_val(cand) != -1 {
                        self.lit_pool.swap(start + 1, start + k);
                        self.watches[cand.0 as usize].push(Watch {
                            blocker: first,
                            cref: w.cref,
                        });
                        found_replacement = true;
                        break;
                    }
                }
                if found_replacement {
                    continue;
                }

                // No replacement found: keep watch and unit-propagate or conflict on `first`.
                ws[j] = new_w;
                j += 1;
                let fval = self.lit_val(first);
                if fval == -1 {
                    if self.lrat.is_some() && self.decision_level() == 0 {
                        self.lrat_log_l0_conflict(w.cref);
                    }
                    conflict = Some(Conflict::Clause(w.cref));
                    break;
                } else if fval == 0 {
                    // Lazy LRAT level-0 unit logging: keep `w.cref` as reason and materialize
                    // unit clauses only on demand (or collapse directly in `lrat_log_l0_conflict`).
                    self.enqueue(first, w.cref);
                }
            }

            // Preserve any untouched watches after early conflict exit.
            while i < len {
                ws[j] = ws[i];
                i += 1;
                j += 1;
            }
            ws.truncate(j);

            // If anything pushed new watches onto `self.watches[widx]` (impossible for false_lit,
            // but defensive), append them.
            if !self.watches[widx].is_empty() {
                ws.extend_from_slice(&self.watches[widx]);
            }
            self.watches[widx] = ws;

            if conflict.is_some() {
                self.qhead = self.trail.len();
                break;
            }
        }
        conflict
    }

    fn next_seen_stamp(&mut self) -> u32 {
        self.seen_stamp = self.seen_stamp.wrapping_add(1);
        if self.seen_stamp == 0 {
            self.seen.fill(0);
            self.seen_stamp = 1;
        }
        self.seen_stamp
    }

    fn compute_learnt_lbd(&mut self) -> u32 {
        self.level_stamp = self.level_stamp.wrapping_add(1);
        if self.level_stamp == 0 {
            self.level_mark.fill(0);
            self.level_stamp = 1;
        }
        let stamp = self.level_stamp;
        let mut lbd = 0u32;
        for &lit in &self.learnt_buf {
            let lvl = self.level[lit.var()] as usize;
            if lvl == 0 {
                continue;
            }
            if lvl >= self.level_mark.len() {
                self.level_mark.resize(lvl + 1, 0);
            }
            if self.level_mark[lvl] != stamp {
                self.level_mark[lvl] = stamp;
                lbd += 1;
            }
        }
        lbd.max(1)
    }

    /// Materialize a lazy level-0 unit clause on demand and return its 1-based LRAT ID.
    /// Does not touch `lrat.l0_seen`, `lrat.hint_buf`, `lrat.res_vars`, or `self.analyze_stack`.
    fn lrat_ensure_l0_unit(&mut self, var: usize) -> u64 {
        let existing = self.lrat.as_ref().unwrap().unit_id[var];
        if existing != 0 {
            return existing;
        }
        let mut stack: Vec<(usize, bool)> = Vec::with_capacity(16);
        let mut hints: Vec<u64> = Vec::with_capacity(8);
        stack.push((var, false));
        while let Some((u, expanded)) = stack.pop() {
            if self.lrat.as_ref().unwrap().unit_id[u] != 0 {
                continue;
            }
            let r = self.reason[u];
            debug_assert!(
                r != REASON_DECISION && (r & REASON_BINARY_BIT) == 0,
                "unmaterialized level-0 var {u} missing clause reason"
            );
            let start = self.clauses[r as usize].start as usize;
            let end = start + self.clauses[r as usize].len as usize;
            if !expanded {
                stack.push((u, true));
                let lrat = self.lrat.as_ref().unwrap();
                for idx in start..end {
                    let qv = self.lit_pool[idx].var();
                    if qv != u && lrat.unit_id[qv] == 0 {
                        stack.push((qv, false));
                    }
                }
            } else {
                hints.clear();
                let lrat = self.lrat.as_mut().unwrap();
                for idx in start..end {
                    let qv = self.lit_pool[idx].var();
                    if qv != u {
                        let uid = lrat.unit_id[qv];
                        debug_assert!(uid != 0, "level-0 antecedent {qv} missing unit_id");
                        hints.push(uid);
                    }
                }
                hints.push(lrat.clause_ids[r as usize]);
                let forced = if self.assigns[u] == 1 {
                    Lit::pos(u)
                } else {
                    Lit::neg_var(u)
                };
                let new_id = lrat.log_add(&[forced], &hints);
                lrat.unit_id[u] = new_id;
            }
        }
        self.lrat.as_ref().unwrap().unit_id[var]
    }

    #[inline]
    fn lrat_push_l0_unit(&mut self, var: usize, stamp: u32) {
        if self.lrat.as_ref().unwrap().l0_seen[var] != stamp {
            let uid = self.lrat_ensure_l0_unit(var);
            let lrat = self.lrat.as_mut().unwrap();
            lrat.l0_seen[var] = stamp;
            lrat.hint_buf.push(uid);
        }
    }

    fn lrat_log_l0_conflict(&mut self, ccref: u32) {
        // Collapse all unmaterialized level-0 reasons directly into the single empty-clause step
        // (avoids emitting tens of thousands of one-use level-0 unit clauses at the end of a proof).
        let stamp = self.next_seen_stamp();
        self.analyze_stack.clear();
        self.lrat.as_mut().unwrap().res_vars.clear();

        let c_start = self.clauses[ccref as usize].start as usize;
        let c_end = c_start + self.clauses[ccref as usize].len as usize;
        for idx in c_start..c_end {
            let qv = self.lit_pool[idx].var();
            if self.lrat.as_ref().unwrap().unit_id[qv] == 0 && self.seen[qv] != stamp {
                self.seen[qv] = stamp;
                self.analyze_stack.push(qv);
                self.lrat.as_mut().unwrap().res_vars.push(qv);
            }
        }
        while let Some(v) = self.analyze_stack.pop() {
            let r = self.reason[v];
            debug_assert!(r != REASON_DECISION && (r & REASON_BINARY_BIT) == 0);
            let start = self.clauses[r as usize].start as usize;
            let end = start + self.clauses[r as usize].len as usize;
            for idx in start..end {
                let qv = self.lit_pool[idx].var();
                if qv != v && self.lrat.as_ref().unwrap().unit_id[qv] == 0 && self.seen[qv] != stamp {
                    self.seen[qv] = stamp;
                    self.analyze_stack.push(qv);
                    self.lrat.as_mut().unwrap().res_vars.push(qv);
                }
            }
        }

        let lrat = self.lrat.as_mut().unwrap();
        let trail_pos = &lrat.trail_pos;
        lrat.res_vars.sort_unstable_by_key(|&v| trail_pos[v]);
        let res_vars = std::mem::take(&mut lrat.res_vars);
        let l0_stamp = lrat.next_l0_stamp();
        lrat.hint_buf.clear();

        // 1. Existing materialized level-0 unit IDs referenced by `res_vars` reasons and `ccref`.
        for &v in &res_vars {
            let r = self.reason[v];
            let start = self.clauses[r as usize].start as usize;
            let end = start + self.clauses[r as usize].len as usize;
            for idx in start..end {
                let qv = self.lit_pool[idx].var();
                if qv != v && lrat.unit_id[qv] != 0 {
                    lrat.push_l0_unit_hint(qv, l0_stamp);
                }
            }
        }
        for idx in c_start..c_end {
            let qv = self.lit_pool[idx].var();
            if lrat.unit_id[qv] != 0 {
                lrat.push_l0_unit_hint(qv, l0_stamp);
            }
        }
        // 2. Unmaterialized level-0 reason clauses in ascending trail order (guaranteed forward UP).
        for &v in &res_vars {
            let r = self.reason[v];
            lrat.hint_buf.push(lrat.clause_ids[r as usize]);
        }
        // 3. Conflict clause last.
        lrat.hint_buf.push(lrat.clause_ids[ccref as usize]);

        let hints = std::mem::take(&mut lrat.hint_buf);
        lrat.log_add(&[], &hints);
        lrat.hint_buf = hints;
        lrat.res_vars = res_vars;
    }

    fn lrat_log_learnt_clause(&mut self, conflict: Conflict, lrat_minimized: bool) -> u64 {
        let ccref = match conflict {
            Conflict::Clause(c) => c,
            Conflict::Binary(_, _) => unreachable!("BINARY_CREF is never used when LRAT is enabled"),
        };

        if !lrat_minimized {
            // Fast O(N) zero-rescan path: `lrat.l0_vars` already holds all level-0 vars seen
            // during the 1-UIP walk & conflict clause, and `lrat.res_cids` already holds all
            // resolved reason clause IDs in strictly reverse trail order!
            let (l0_vars, stamp) = {
                let lrat = self.lrat.as_mut().unwrap();
                lrat.res_cids.reverse();
                let l0_vars = std::mem::take(&mut lrat.l0_vars);
                let stamp = lrat.next_l0_stamp();
                lrat.hint_buf.clear();
                (l0_vars, stamp)
            };
            for &v in &l0_vars {
                self.lrat_push_l0_unit(v, stamp);
            }
            let lrat = self.lrat.as_mut().unwrap();
            let l0_hints = std::mem::take(&mut lrat.hint_buf);
            let res_cids = std::mem::take(&mut lrat.res_cids);
            let last_hint = lrat.clause_ids[ccref as usize];
            let new_id = lrat.log_add_parts(&self.learnt_buf, &l0_hints, &res_cids, last_hint);
            lrat.hint_buf = l0_hints;
            lrat.res_cids = res_cids;
            lrat.l0_vars = l0_vars;
            return new_id;
        }

        let (res_vars, stamp) = {
            let lrat = self.lrat.as_mut().unwrap();
            let trail_pos = &lrat.trail_pos;
            lrat.res_vars.sort_unstable_by_key(|&v| trail_pos[v]);
            lrat.res_vars.dedup();
            let res_vars = std::mem::take(&mut lrat.res_vars);
            let stamp = lrat.next_l0_stamp();
            lrat.hint_buf.clear();
            (res_vars, stamp)
        };

        // 1. Collect all unique level-0 unit clause IDs needed by resolved reasons & conflict.
        for &v in &res_vars {
            let r = self.reason[v];
            debug_assert!(r != REASON_DECISION && (r & REASON_BINARY_BIT) == 0);
            let start = self.clauses[r as usize].start as usize;
            let end = start + self.clauses[r as usize].len as usize;
            for idx in start..end {
                let q = self.lit_pool[idx];
                if self.level[q.var()] == 0 {
                    self.lrat_push_l0_unit(q.var(), stamp);
                }
            }
        }
        {
            let start = self.clauses[ccref as usize].start as usize;
            let end = start + self.clauses[ccref as usize].len as usize;
            for idx in start..end {
                let q = self.lit_pool[idx];
                if self.level[q.var()] == 0 {
                    self.lrat_push_l0_unit(q.var(), stamp);
                }
            }
        }

        // 2. Append resolved reason clause IDs in ascending trail order (guaranteed forward UP).
        let lrat = self.lrat.as_mut().unwrap();
        lrat.hint_buf.reserve(res_vars.len() + 1);
        for &v in &res_vars {
            let r = self.reason[v];
            lrat.hint_buf.push(lrat.clause_ids[r as usize]);
        }
        // 3. Append the conflict clause ID last (triggers conflict).
        lrat.hint_buf.push(lrat.clause_ids[ccref as usize]);

        let hints = std::mem::take(&mut lrat.hint_buf);
        let new_id = lrat.log_add(&self.learnt_buf, &hints);
        lrat.hint_buf = hints;
        lrat.res_vars = res_vars;
        new_id
    }

    fn lrat_log_failed_lit(&mut self, probe_lit: Lit, ccref: u32) -> u64 {
        let stamp = self.next_seen_stamp();
        self.analyze_stack.clear();
        self.seen[probe_lit.var()] = stamp;
        let lrat = self.lrat.as_mut().unwrap();
        lrat.res_vars.clear();

        let c_start = self.clauses[ccref as usize].start as usize;
        let c_end = c_start + self.clauses[ccref as usize].len as usize;
        for idx in c_start..c_end {
            let qv = self.lit_pool[idx].var();
            if self.level[qv] == 1 && self.seen[qv] != stamp {
                self.seen[qv] = stamp;
                self.analyze_stack.push(qv);
                self.lrat.as_mut().unwrap().res_vars.push(qv);
            }
        }
        while let Some(v) = self.analyze_stack.pop() {
            let r = self.reason[v];
            debug_assert!(r != REASON_DECISION && (r & REASON_BINARY_BIT) == 0);
            let start = self.clauses[r as usize].start as usize;
            let end = start + self.clauses[r as usize].len as usize;
            for idx in start..end {
                let qv = self.lit_pool[idx].var();
                if self.level[qv] == 1 && self.seen[qv] != stamp {
                    self.seen[qv] = stamp;
                    self.analyze_stack.push(qv);
                    self.lrat.as_mut().unwrap().res_vars.push(qv);
                }
            }
        }

        let (res_vars, l0_stamp) = {
            let lrat = self.lrat.as_mut().unwrap();
            let trail_pos = &lrat.trail_pos;
            lrat.res_vars.sort_unstable_by_key(|&v| trail_pos[v]);
            let res_vars = std::mem::take(&mut lrat.res_vars);
            let l0_stamp = lrat.next_l0_stamp();
            lrat.hint_buf.clear();
            (res_vars, l0_stamp)
        };

        for &v in &res_vars {
            let r = self.reason[v];
            let start = self.clauses[r as usize].start as usize;
            let end = start + self.clauses[r as usize].len as usize;
            for idx in start..end {
                let q = self.lit_pool[idx];
                if self.level[q.var()] == 0 {
                    self.lrat_push_l0_unit(q.var(), l0_stamp);
                }
            }
        }
        for idx in c_start..c_end {
            let q = self.lit_pool[idx];
            if self.level[q.var()] == 0 {
                self.lrat_push_l0_unit(q.var(), l0_stamp);
            }
        }
        let lrat = self.lrat.as_mut().unwrap();
        for &v in &res_vars {
            let r = self.reason[v];
            lrat.hint_buf.push(lrat.clause_ids[r as usize]);
        }
        lrat.hint_buf.push(lrat.clause_ids[ccref as usize]);

        let hints = std::mem::take(&mut lrat.hint_buf);
        let forced = probe_lit.neg();
        let new_id = lrat.log_add(&[forced], &hints);
        lrat.hint_buf = hints;
        lrat.res_vars = res_vars;
        new_id
    }

    /// Derive binary clause `[!p1, !p2]` when `p1` is the sole decision at level 1 and `!p2`
    /// was propagated at level 1 (`reason[p2.var()]` is a clause `cref`).
    /// Returns `None` if `reason[p2.var()]` is ALREADY the exact binary clause `[!p1, !p2]`,
    /// else returns `Some(new_lrat_id)` after logging `[!p1, !p2]` with exact LRAT hints.
    fn lrat_log_implied_binary(&mut self, p1: Lit, p2: Lit) -> Option<u64> {
        let r_p2 = self.reason[p2.var()];
        debug_assert!(r_p2 != REASON_DECISION && (r_p2 & REASON_BINARY_BIT) == 0);
        let r_start = self.clauses[r_p2 as usize].start as usize;
        let r_len = self.clauses[r_p2 as usize].len as usize;
        let r_end = r_start + r_len;

        // Avoid emitting a duplicate binary clause if `r_p2` is already `{!p1, !p2}`.
        if r_len == 2 {
            let a = self.lit_pool[r_start];
            let b = self.lit_pool[r_start + 1];
            if (a == p2.neg() && b == p1.neg()) || (a == p1.neg() && b == p2.neg()) {
                return None;
            }
        }

        let stamp = self.next_seen_stamp();
        self.analyze_stack.clear();
        self.seen[p1.var()] = stamp;
        self.seen[p2.var()] = stamp;
        self.lrat.as_mut().unwrap().res_vars.clear();

        for idx in r_start..r_end {
            let qv = self.lit_pool[idx].var();
            if self.level[qv] == 1 && self.seen[qv] != stamp {
                self.seen[qv] = stamp;
                self.analyze_stack.push(qv);
                self.lrat.as_mut().unwrap().res_vars.push(qv);
            }
        }
        while let Some(v) = self.analyze_stack.pop() {
            let r = self.reason[v];
            debug_assert!(r != REASON_DECISION && (r & REASON_BINARY_BIT) == 0);
            let start = self.clauses[r as usize].start as usize;
            let end = start + self.clauses[r as usize].len as usize;
            for idx in start..end {
                let qv = self.lit_pool[idx].var();
                if self.level[qv] == 1 && self.seen[qv] != stamp {
                    self.seen[qv] = stamp;
                    self.analyze_stack.push(qv);
                    self.lrat.as_mut().unwrap().res_vars.push(qv);
                }
            }
        }

        let (res_vars, l0_stamp) = {
            let lrat = self.lrat.as_mut().unwrap();
            let trail_pos = &lrat.trail_pos;
            lrat.res_vars.sort_unstable_by_key(|&v| trail_pos[v]);
            let res_vars = std::mem::take(&mut lrat.res_vars);
            let l0_stamp = lrat.next_l0_stamp();
            lrat.hint_buf.clear();
            (res_vars, l0_stamp)
        };

        for &v in &res_vars {
            let r = self.reason[v];
            let start = self.clauses[r as usize].start as usize;
            let end = start + self.clauses[r as usize].len as usize;
            for idx in start..end {
                let q = self.lit_pool[idx];
                if self.level[q.var()] == 0 {
                    self.lrat_push_l0_unit(q.var(), l0_stamp);
                }
            }
        }
        for idx in r_start..r_end {
            let q = self.lit_pool[idx];
            if self.level[q.var()] == 0 {
                self.lrat_push_l0_unit(q.var(), l0_stamp);
            }
        }
        let lrat = self.lrat.as_mut().unwrap();
        for &v in &res_vars {
            let r = self.reason[v];
            lrat.hint_buf.push(lrat.clause_ids[r as usize]);
        }
        lrat.hint_buf.push(lrat.clause_ids[r_p2 as usize]);

        let hints = std::mem::take(&mut lrat.hint_buf);
        let clause = [p1.neg(), p2.neg()];
        let new_id = lrat.log_add(&clause, &hints);
        lrat.hint_buf = hints;
        lrat.res_vars = res_vars;
        Some(new_id)
    }

    /// Conflict-budgeted LRAT-certified assumption check for a unit `[l]` or binary `[l1, l2]`
    /// equivalence/implication clause (used by bottom-up Certified FRAIG with ZERO new TCB rules).
    ///
    /// Every learned clause derived during search is a genuine RUP consequence of the base
    /// formula and is permanently retained with exact LRAT antecedent hints.
    pub fn prove_clause_lrat(
        &mut self,
        target: &[Lit],
        max_conflicts: u64,
        deadline: Option<std::time::Instant>,
    ) -> ProveClauseOutcome {
        debug_assert!(self.lrat.is_some());
        debug_assert!(!target.is_empty() && target.len() <= 2);
        self.cancel_until(0);
        if !self.ok {
            return ProveClauseOutcome::GlobalUnsat;
        }
        if let Some(dl) = deadline {
            if std::time::Instant::now() >= dl {
                return ProveClauseOutcome::Unknown;
            }
        }

        // Clean `target` against level-0 units and build negated assumption cube `assumps`.
        let mut assumps: [Lit; 2] = [Lit(0); 2];
        let mut na = 0usize;
        for &lit in target {
            match self.lit_val(lit) {
                1 => return ProveClauseOutcome::AlreadyImplied,
                -1 => continue,
                _ => {
                    let neg = lit.neg();
                    if na == 1 {
                        if assumps[0] == neg {
                            continue; // Duplicate literal in target.
                        }
                        if assumps[0] == lit {
                            return ProveClauseOutcome::AlreadyImplied; // Tautology.
                        }
                    }
                    assumps[na] = neg;
                    na += 1;
                }
            }
        }
        if na == 0 {
            return ProveClauseOutcome::Unknown;
        }

        let start_conflicts = self.stats.conflicts;
        loop {
            if let Some(conflict) = self.propagate() {
                self.stats.conflicts += 1;
                let cur_lvl = self.decision_level();
                if cur_lvl == 0 {
                    // `propagate()` already logged empty clause at level 0.
                    self.ok = false;
                    return ProveClauseOutcome::GlobalUnsat;
                }
                if cur_lvl == 1 {
                    let ccref = match conflict {
                        Conflict::Clause(c) => c,
                        Conflict::Binary(_, _) => unreachable!(),
                    };
                    let p1 = assumps[0];
                    let new_id = self.lrat_log_failed_lit(p1, ccref);
                    self.cancel_until(0);
                    let forced = p1.neg();
                    if self.lit_val(forced) == -1 {
                        let existing = self.lrat_ensure_l0_unit(forced.var());
                        self.lrat.as_mut().unwrap().log_add(&[], &[existing, new_id]);
                        self.ok = false;
                        return ProveClauseOutcome::GlobalUnsat;
                    }
                    if self.lit_val(forced) == 0 {
                        self.lrat.as_mut().unwrap().unit_id[forced.var()] = new_id;
                        self.enqueue(forced, REASON_DECISION);
                        if self.propagate().is_some() {
                            self.ok = false;
                            return ProveClauseOutcome::GlobalUnsat;
                        }
                    }
                    return ProveClauseOutcome::Proved;
                }

                // Conflict at level >= 2: standard 1-UIP + exact LRAT logging.
                let (bt_level, lbd, lrat_id) = self.analyze(conflict);
                self.stats.learnt_clauses += 1;
                self.cancel_until(bt_level);
                match self.learnt_buf.len() {
                    1 => {
                        let u = self.learnt_buf[0];
                        self.lrat.as_mut().unwrap().unit_id[u.var()] = lrat_id;
                        self.enqueue(u, REASON_DECISION);
                    }
                    _ => {
                        let first = self.learnt_buf[0];
                        let learnt_tmp = std::mem::take(&mut self.learnt_buf);
                        let cref = self.attach_clause(&learnt_tmp, true, lbd);
                        self.learnt_buf = learnt_tmp;
                        let lrat = self.lrat.as_mut().unwrap();
                        debug_assert_eq!(lrat.clause_ids.len(), cref as usize);
                        lrat.clause_ids.push(lrat_id);
                        self.cla_bump(cref);
                        self.enqueue(first, cref);
                    }
                }
                self.var_decay_activity();
                self.cla_decay_activity();

                if self.stats.conflicts - start_conflicts >= max_conflicts {
                    self.cancel_until(0);
                    return ProveClauseOutcome::Unknown;
                }
                if let Some(dl) = deadline {
                    if (self.stats.conflicts & 63) == 0 && std::time::Instant::now() >= dl {
                        self.cancel_until(0);
                        return ProveClauseOutcome::Unknown;
                    }
                }
                if self.lrat.as_ref().is_some_and(|l| l.budget_exceeded) {
                    self.cancel_until(0);
                    return ProveClauseOutcome::Unknown;
                }
                continue;
            }

            // No conflict after BCP. If we backtracked to level 0, re-check `assumps`.
            if self.decision_level() == 0 {
                let mut write = 0usize;
                for i in 0..na {
                    let p = assumps[i];
                    match self.lit_val(p) {
                        -1 => return ProveClauseOutcome::Proved, // `!p` proved at level 0!
                        1 => continue,                           // `p` fixed true at level 0.
                        _ => {
                            assumps[write] = p;
                            write += 1;
                        }
                    }
                }
                na = write;
                if na == 0 {
                    return ProveClauseOutcome::Unknown;
                }
            }

            let d = self.decision_level() as usize;
            if d < na {
                let p = assumps[d];
                match self.lit_val(p) {
                    0 => {
                        self.new_decision_level();
                        self.enqueue(p, REASON_DECISION);
                        continue;
                    }
                    -1 => {
                        if self.level[p.var()] == 0 {
                            self.cancel_until(0);
                            return ProveClauseOutcome::Proved;
                        }
                        debug_assert_eq!(d, 1);
                        let p1 = assumps[0];
                        let maybe_id = self.lrat_log_implied_binary(p1, p);
                        self.cancel_until(0);
                        if let Some(new_id) = maybe_id {
                            let cl = [p1.neg(), p.neg()];
                            let cref = self.attach_clause(&cl, true, 2);
                            let lrat = self.lrat.as_mut().unwrap();
                            debug_assert_eq!(lrat.clause_ids.len(), cref as usize);
                            lrat.clause_ids.push(new_id);
                        }
                        return ProveClauseOutcome::Proved;
                    }
                    _ => {
                        // `p` already implied true at level 1 -> push empty decision level 2.
                        self.new_decision_level();
                        continue;
                    }
                }
            }

            if (self.num_learnts_active as f64) >= self.max_learnts {
                self.reduce_db();
            }
            match self.pick_branch_lit() {
                Some(next) => {
                    self.stats.decisions += 1;
                    self.new_decision_level();
                    self.enqueue(next, REASON_DECISION);
                }
                None => {
                    // Complete satisfying assignment of the full formula!
                    return ProveClauseOutcome::GlobalSat;
                }
            }
        }
    }

    fn analyze(&mut self, conflict: Conflict) -> (u32, u32, u64) {
        let cur_level = self.decision_level();
        let stamp = self.next_seen_stamp();
        self.learnt_buf.clear();
        self.learnt_buf.push(Lit(0)); // Slot for 1-UIP asserting literal.
        let is_lrat = self.lrat.is_some();
        if let Some(ref mut lrat) = self.lrat {
            lrat.res_vars.clear();
            lrat.res_cids.clear();
            lrat.l0_vars.clear();
        }

        let mut path_c = 0u32;
        let mut abstract_levels = 0u64;

        // Process initial conflict clause.
        match conflict {
            Conflict::Binary(a, b) => {
                for q in [a, b] {
                    let v = q.var();
                    let lvl = self.level[v];
                    if lvl == 0 || self.seen[v] == stamp {
                        continue;
                    }
                    self.seen[v] = stamp;
                    self.var_bump(v);
                    if lvl == cur_level {
                        path_c += 1;
                    } else {
                        self.learnt_buf.push(q);
                        abstract_levels |= 1u64 << (lvl & 63);
                    }
                }
            }
            Conflict::Clause(cref) => {
                self.cla_bump(cref);
                let start = self.clauses[cref as usize].start as usize;
                let end = start + self.clauses[cref as usize].len as usize;
                for idx in start..end {
                    let q = self.lit_pool[idx];
                    let v = q.var();
                    let lvl = self.level[v];
                    if lvl == 0 {
                        if let Some(ref mut lrat) = self.lrat {
                            lrat.l0_vars.push(v);
                        }
                        continue;
                    }
                    if self.seen[v] == stamp {
                        continue;
                    }
                    self.seen[v] = stamp;
                    self.var_bump(v);
                    if lvl == cur_level {
                        path_c += 1;
                    } else {
                        self.learnt_buf.push(q);
                        abstract_levels |= 1u64 << (lvl & 63);
                    }
                }
            }
        }

        // Walk backwards on trail until 1-UIP (`path_c == 0`).
        let mut trail_idx = self.trail.len();
        let mut resolved_cur: usize = 0;
        let uip = loop {
            trail_idx -= 1;
            let p = self.trail[trail_idx];
            if self.seen[p.var()] != stamp {
                continue;
            }
            path_c -= 1;
            if path_c == 0 {
                break p;
            }
            resolved_cur += 1;
            let r = self.reason[p.var()];
            debug_assert_ne!(r, REASON_DECISION);
            if let Some(ref mut lrat) = self.lrat {
                lrat.res_vars.push(p.var());
                lrat.res_cids.push(lrat.clause_ids[r as usize]);
            }
            let skip_deep_bump = is_lrat && resolved_cur > 128;
            if (r & REASON_BINARY_BIT) != 0 {
                let q = Lit(r & !REASON_BINARY_BIT);
                let v = q.var();
                let lvl = self.level[v];
                if lvl > 0 && self.seen[v] != stamp {
                    self.seen[v] = stamp;
                    if lvl == cur_level {
                        path_c += 1;
                        if !skip_deep_bump {
                            self.var_bump(v);
                        }
                    } else {
                        self.var_bump(v);
                        self.learnt_buf.push(q);
                        abstract_levels |= 1u64 << (lvl & 63);
                    }
                }
            } else {
                self.cla_bump(r);
                let start = self.clauses[r as usize].start as usize;
                let end = start + self.clauses[r as usize].len as usize;
                for idx in start..end {
                    let q = self.lit_pool[idx];
                    let v = q.var();
                    let lvl = self.level[v];
                    if lvl == 0 {
                        if let Some(ref mut lrat) = self.lrat {
                            lrat.l0_vars.push(v);
                        }
                    } else if self.seen[v] != stamp {
                        self.seen[v] = stamp;
                        if lvl == cur_level {
                            path_c += 1;
                            if !skip_deep_bump {
                                self.var_bump(v);
                            }
                        } else {
                            self.var_bump(v);
                            self.learnt_buf.push(q);
                            abstract_levels |= 1u64 << (lvl & 63);
                        }
                    }
                }
            }
        };

        self.learnt_buf[0] = uip.neg();

        // Recursive self-subsuming clause minimization (MiniSat style).
        // When LRAT is active on a huge single-level gate chain (`resolved_cur > 256`), skip
        // minimization so `lrat.res_vars` stays strictly reverse-sorted (O(N) reverse instead of
        // O(N log N) sort) and avoids expanding thousands of lower-level circuit gates into hints.
        let mut lrat_minimized = false;
        if !(is_lrat && resolved_cur > 256) {
            let min_stamp = self.next_seen_stamp();
            for &lit in &self.learnt_buf {
                self.seen[lit.var()] = min_stamp;
            }
            let mut write = 1usize;
            for read in 1..self.learnt_buf.len() {
                let lit = self.learnt_buf[read];
                if self.reason[lit.var()] == REASON_DECISION
                    || !self.lit_redundant(lit.var(), min_stamp, abstract_levels)
                {
                    self.learnt_buf[write] = lit;
                    write += 1;
                } else if let Some(ref mut lrat) = self.lrat {
                    lrat_minimized = true;
                    lrat.res_vars.push(lit.var());
                    lrat.res_vars.extend_from_slice(&self.min_temp);
                }
            }
            self.learnt_buf.truncate(write);
        }

        // Compute backtrack level and place highest-level literal at index 1.
        let bt_level = if self.learnt_buf.len() == 1 {
            0
        } else {
            let mut max_idx = 1usize;
            let mut max_lvl = self.level[self.learnt_buf[1].var()];
            for i in 2..self.learnt_buf.len() {
                let lvl = self.level[self.learnt_buf[i].var()];
                if lvl > max_lvl {
                    max_lvl = lvl;
                    max_idx = i;
                }
            }
            self.learnt_buf.swap(1, max_idx);
            max_lvl
        };

        // Compute LBD of the learnt clause without allocating.
        let lbd = self.compute_learnt_lbd();
        let lrat_id = if self.lrat.is_some() {
            self.lrat_log_learnt_clause(conflict, lrat_minimized)
        } else {
            0
        };

        (bt_level, lbd, lrat_id)
    }

    fn lit_redundant(&mut self, start_var: usize, stamp: u32, abstract_levels: u64) -> bool {
        self.analyze_stack.clear();
        self.min_temp.clear();
        self.analyze_stack.push(start_var);
        // When LRAT logging is active, avoid deep recursive minimization across tens of
        // thousands of lower-level circuit gates (which trades 1 literal for 50k+ extra LRAT hints).
        let lrat_cap = if self.lrat.is_some() { 4 } else { usize::MAX };

        while let Some(v) = self.analyze_stack.pop() {
            let r = self.reason[v];
            debug_assert_ne!(r, REASON_DECISION);
            if (r & REASON_BINARY_BIT) != 0 {
                let q = Lit(r & !REASON_BINARY_BIT);
                let qv = q.var();
                let lvl = self.level[qv];
                if lvl == 0 || self.seen[qv] == stamp {
                    continue;
                }
                if self.reason[qv] == REASON_DECISION || (abstract_levels & (1u64 << (lvl & 63))) == 0 {
                    for &tv in &self.min_temp {
                        self.seen[tv] = 0;
                    }
                    return false;
                }
                self.seen[qv] = stamp;
                self.min_temp.push(qv);
                self.analyze_stack.push(qv);
            } else {
                let start = self.clauses[r as usize].start as usize;
                let end = start + self.clauses[r as usize].len as usize;
                for idx in start..end {
                    let q = self.lit_pool[idx];
                    let qv = q.var();
                    let lvl = self.level[qv];
                    if lvl == 0 || self.seen[qv] == stamp {
                        continue;
                    }
                    if self.reason[qv] == REASON_DECISION
                        || (abstract_levels & (1u64 << (lvl & 63))) == 0
                        || self.min_temp.len() >= lrat_cap
                    {
                        for &tv in &self.min_temp {
                            self.seen[tv] = 0;
                        }
                        return false;
                    }
                    self.seen[qv] = stamp;
                    self.min_temp.push(qv);
                    self.analyze_stack.push(qv);
                }
            }
        }
        true
    }

    fn reduce_db(&mut self) {
        let mut locked: Vec<bool> = vec![false; self.clauses.len()];
        for &lit in &self.trail {
            let r = self.reason[lit.var()];
            if r != REASON_DECISION && (r & REASON_BINARY_BIT) == 0 {
                locked[r as usize] = true;
            }
        }

        let mut candidates: Vec<usize> = Vec::new();
        for (idx, cl) in self.clauses.iter().enumerate() {
            if cl.learned && !cl.deleted && cl.lbd > 2 && !locked[idx] {
                candidates.push(idx);
            }
        }

        // Sort worst clauses first: higher LBD first, then lower activity.
        candidates.sort_unstable_by(|&a, &b| {
            let ca = &self.clauses[a];
            let cb = &self.clauses[b];
            cb.lbd
                .cmp(&ca.lbd)
                .then_with(|| ca.activity.total_cmp(&cb.activity))
        });

        let to_remove = candidates.len() / 2;
        if let Some(ref mut lrat) = self.lrat {
            lrat.del_buf.clear();
        }
        for &idx in &candidates[..to_remove] {
            let cl = &mut self.clauses[idx];
            cl.deleted = true;
            self.num_learnts_active = self.num_learnts_active.saturating_sub(1);
            if let Some(ref mut p) = self.proof {
                let start = cl.start as usize;
                let end = start + cl.len as usize;
                p.steps.push(ProofStep::Del(self.lit_pool[start..end].to_vec()));
            }
            if let Some(ref mut lrat) = self.lrat {
                let cid = lrat.clause_ids[idx];
                if cid != 0 {
                    lrat.del_buf.push(cid);
                    lrat.clause_ids[idx] = 0;
                }
            }
        }
        if let Some(ref mut lrat) = self.lrat {
            let dels = std::mem::take(&mut lrat.del_buf);
            lrat.log_delete_batch(&dels);
            lrat.del_buf = dels;
        }
        self.max_learnts *= 1.15;
    }

    fn pick_branch_lit(&mut self) -> Option<Lit> {
        while let Some(v) = self.heap.pop(&self.activity) {
            if self.assigns[v] == 0 {
                let lit = if self.saved_phase[v] {
                    Lit::pos(v)
                } else {
                    Lit::neg_var(v)
                };
                return Some(lit);
            }
        }
        None
    }

    /// Solve under optional assumption literals and an optional conflict budget.
    pub fn solve_with_assumptions(
        &mut self,
        assumptions: &[Lit],
        max_conflicts: Option<u64>,
    ) -> SolveStatus {
        self.solve_with_assumptions_deadline(assumptions, max_conflicts, None)
    }

    /// Periodically rephase saved polarities (CaDiCaL/Kissat style) to escape bad phase basins.
    fn rephase(&mut self) {
        self.rephase_count += 1;
        match self.rephase_count % 5 {
            0 | 3 => {
                // Target phase: copy best-seen trail phases!
                self.saved_phase.copy_from_slice(&self.best_phase);
            }
            1 => {
                for p in &mut self.saved_phase {
                    *p = false;
                }
            }
            2 => {
                for p in &mut self.saved_phase {
                    *p = true;
                }
            }
            _ => {
                for p in &mut self.saved_phase {
                    *p = !*p;
                }
            }
        }
    }

    /// DRAT-sound root-level failed-literal probing on top-activity unassigned variables.
    /// Returns `false` if root-level UNSAT is derived!
    fn probe_failed_literals(&mut self, max_candidates: usize) -> bool {
        debug_assert_eq!(self.decision_level(), 0);
        if !self.ok {
            return false;
        }
        // Pick up to `max_candidates` highest-activity unassigned variables.
        let mut cands: Vec<usize> = (0..self.num_vars)
            .filter(|&v| self.assigns[v] == 0)
            .collect();
        if cands.is_empty() {
            return true;
        }
        if cands.len() > max_candidates {
            cands.select_nth_unstable_by(max_candidates, |&a, &b| {
                self.activity[b]
                    .partial_cmp(&self.activity[a])
                    .unwrap_or(std::cmp::Ordering::Equal)
            });
            cands.truncate(max_candidates);
        }

        for v in cands {
            if self.assigns[v] != 0 {
                continue;
            }
            for sign in [false, true] {
                if self.assigns[v] != 0 {
                    break;
                }
                let probe_lit = if sign { Lit::pos(v) } else { Lit::neg_var(v) };
                self.new_decision_level();
                self.enqueue(probe_lit, REASON_DECISION);
                let conflict = self.propagate();
                let lrat_forced_id = if let (Some(Conflict::Clause(ccref)), true) =
                    (conflict, self.lrat.is_some())
                {
                    self.lrat_log_failed_lit(probe_lit, ccref)
                } else {
                    0
                };
                self.cancel_until(0);
                if conflict.is_some() {
                    // `probe_lit` directly causes a BCP conflict -> `!probe_lit` is a 1-step RUP unit!
                    let forced = probe_lit.neg();
                    if let Some(ref mut p) = self.proof {
                        p.steps.push(ProofStep::Add(vec![forced]));
                    }
                    if self.lit_val(forced) == -1 {
                        if let Some(ref mut p) = self.proof {
                            p.steps.push(ProofStep::Add(Vec::new()));
                        }
                        if self.lrat.is_some() {
                            let existing = self.lrat_ensure_l0_unit(forced.var());
                            self.lrat.as_mut().unwrap().log_add(&[], &[existing, lrat_forced_id]);
                        }
                        self.ok = false;
                        return false;
                    }
                    if self.lit_val(forced) == 0 {
                        if let Some(ref mut lrat) = self.lrat {
                            lrat.unit_id[forced.var()] = lrat_forced_id;
                        }
                        self.enqueue(forced, REASON_DECISION);
                        if self.propagate().is_some() {
                            if let Some(ref mut p) = self.proof {
                                p.steps.push(ProofStep::Add(Vec::new()));
                            }
                            self.ok = false;
                            return false;
                        }
                    }
                }
            }
        }
        true
    }

    /// Boost a small set of local cone variables above the current heap top so incremental
    /// assumption checks (such as FRAIG equivalence checks) branch on the active cone first.
    /// Earlier entries in `vars` (closest to the miter root / ITE selectors) receive slightly
    /// higher priority so the heap pops them before deeper leaves.
    pub fn focus_vars(&mut self, vars: &[usize]) {
        if vars.is_empty() {
            return;
        }
        let top_act = self
            .heap
            .heap
            .first()
            .map(|&v| self.activity[v])
            .unwrap_or(0.0);
        let step = (self.var_inc * 0.05).max(1e-30);
        let n = vars.len();
        let mut need_rescale = false;
        for (i, &v) in vars.iter().enumerate() {
            if v < self.num_vars && self.assigns[v] == 0 {
                let boost = (top_act + self.var_inc).max(self.var_inc) + ((n - i) as f64) * step;
                if self.activity[v] < boost {
                    self.activity[v] = boost;
                    if boost > 1e100 {
                        need_rescale = true;
                    }
                    self.heap.bump(v, &self.activity);
                }
            }
        }
        if need_rescale {
            for a in &mut self.activity {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
    }

    /// Solve under optional assumption literals, conflict budget, and real wall-clock deadline.
    pub fn solve_with_assumptions_deadline(
        &mut self,
        assumptions: &[Lit],
        max_conflicts: Option<u64>,
        deadline: Option<std::time::Instant>,
    ) -> SolveStatus {
        self.cancel_until(0);
        if !self.ok {
            return SolveStatus::Unsat;
        }
        if let Some(dl) = deadline {
            if std::time::Instant::now() >= dl {
                return SolveStatus::Unknown;
            }
        }

        let start_conflicts = self.stats.conflicts;
        let mut restart_idx = 0u64;
        let mut conflicts_since_restart = 0u64;
        let mut stable_restart_limit = luby(restart_idx) * 128;
        let mut focused_mode = true;
        let mut mode_switch_at = start_conflicts + 2_000;
        let mut mode_span = 2_000u64;
        let mut next_rephase = start_conflicts + 2_500;
        let mut rephase_span = 2_500u64;
        let mut next_probe = start_conflicts + 4_000;
        self.best_trail_len = self.trail.len();

        loop {
            if let Some(conflict) = self.propagate() {
                self.stats.conflicts += 1;
                conflicts_since_restart += 1;

                if self.decision_level() == 0 {
                    if let Some(ref mut p) = self.proof {
                        p.steps.push(ProofStep::Add(Vec::new()));
                    }
                    self.ok = false;
                    return SolveStatus::Unsat;
                }

                // Snapshot target phases whenever the trail sets a clear new record!
                if self.trail.len() > self.best_trail_len + 16 {
                    self.best_trail_len = self.trail.len();
                    for &lit in &self.trail {
                        self.best_phase[lit.var()] = !lit.is_neg();
                    }
                }

                let (bt_level, lbd, lrat_id) = self.analyze(conflict);
                self.stats.learnt_clauses += 1;

                // Update Glucose/CaDiCaL fast & slow LBD EMAs with exact 1/n warmup!
                let lbd_f = lbd as f64;
                let n = self.stats.conflicts as f64;
                let fast_alpha = (1.0 / n).max(1.0 / 32.0);
                let slow_alpha = (1.0 / n).max(1.0 / 100_000.0);
                self.lbd_fast_ema += (lbd_f - self.lbd_fast_ema) * fast_alpha;
                self.lbd_slow_ema += (lbd_f - self.lbd_slow_ema) * slow_alpha;

                if let Some(ref mut p) = self.proof {
                    p.steps.push(ProofStep::Add(self.learnt_buf.clone()));
                }

                self.cancel_until(bt_level);

                match self.learnt_buf.len() {
                    1 => {
                        let u = self.learnt_buf[0];
                        if let Some(ref mut lrat) = self.lrat {
                            lrat.unit_id[u.var()] = lrat_id;
                        }
                        self.enqueue(u, REASON_DECISION);
                    }
                    2 if self.lrat.is_none() => {
                        let a = self.learnt_buf[0];
                        let b = self.learnt_buf[1];
                        self.watches[a.0 as usize].push(Watch {
                            blocker: b,
                            cref: BINARY_CREF,
                        });
                        self.watches[b.0 as usize].push(Watch {
                            blocker: a,
                            cref: BINARY_CREF,
                        });
                        self.enqueue(a, REASON_BINARY_BIT | b.0);
                    }
                    _ => {
                        let first = self.learnt_buf[0];
                        let learnt_tmp = std::mem::take(&mut self.learnt_buf);
                        let cref = self.attach_clause(&learnt_tmp, true, lbd);
                        self.learnt_buf = learnt_tmp;
                        if let Some(ref mut lrat) = self.lrat {
                            debug_assert_eq!(lrat.clause_ids.len(), cref as usize);
                            lrat.clause_ids.push(lrat_id);
                        }
                        self.cla_bump(cref);
                        self.enqueue(first, cref);
                    }
                }

                self.var_decay_activity();
                self.cla_decay_activity();

                if let Some(limit) = max_conflicts {
                    if self.stats.conflicts - start_conflicts >= limit {
                        self.cancel_until(0);
                        return SolveStatus::Unknown;
                    }
                }
                if let Some(dl) = deadline {
                    if (self.stats.conflicts & 511) == 0 && std::time::Instant::now() >= dl {
                        self.cancel_until(0);
                        return SolveStatus::Unknown;
                    }
                }
            } else {
                // Alternate between focused (agile Glucose EMA restarts) and stable (Luby + target phases).
                if self.stats.conflicts >= mode_switch_at {
                    focused_mode = !focused_mode;
                    mode_span = (mode_span.saturating_mul(3) / 2).min(40_000);
                    mode_switch_at = self.stats.conflicts + mode_span;
                    self.cancel_until(0);
                }

                let should_restart = if focused_mode {
                    conflicts_since_restart >= 25 && self.lbd_fast_ema * 0.85 > self.lbd_slow_ema
                } else {
                    conflicts_since_restart >= stable_restart_limit
                };
                if should_restart {
                    self.stats.restarts += 1;
                    conflicts_since_restart = 0;
                    if !focused_mode {
                        restart_idx += 1;
                        stable_restart_limit = luby(restart_idx) * 128;
                    }
                    self.cancel_until(0);

                    // Periodic target-phase rephasing at level 0.
                    if self.stats.conflicts >= next_rephase {
                        self.rephase();
                        rephase_span = (rephase_span + 1_000).min(16_000);
                        next_rephase = self.stats.conflicts + rephase_span;
                    }

                    // Periodic DRAT-sound failed-literal probing at level 0 (only on hard >4k-conflict proofs).
                    if assumptions.is_empty()
                        && self.num_vars >= 128
                        && self.stats.conflicts >= next_probe
                    {
                        next_probe = self.stats.conflicts + 16_000;
                        if !self.probe_failed_literals(48) {
                            return SolveStatus::Unsat;
                        }
                    }
                    continue;
                }

                if (self.num_learnts_active as f64) >= self.max_learnts {
                    self.reduce_db();
                }

                // First enforce assumptions.
                let mut assumption_chosen = false;
                while (self.decision_level() as usize) < assumptions.len() {
                    let p = assumptions[self.decision_level() as usize];
                    let val = self.lit_val(p);
                    if val == 1 {
                        self.new_decision_level();
                    } else if val == -1 {
                        // Conflict directly with an assumption!
                        self.cancel_until(0);
                        return SolveStatus::Unsat;
                    } else {
                        self.new_decision_level();
                        self.enqueue(p, REASON_DECISION);
                        assumption_chosen = true;
                        break;
                    }
                }
                if assumption_chosen {
                    continue;
                }

                // Pick next branching decision.
                match self.pick_branch_lit() {
                    Some(next) => {
                        self.stats.decisions += 1;
                        self.new_decision_level();
                        self.enqueue(next, REASON_DECISION);
                    }
                    None => {
                        return SolveStatus::Sat;
                    }
                }
            }
        }
    }

    pub fn solve(&mut self) -> SolveStatus {
        self.solve_with_assumptions(&[], None)
    }

    /// Independent sanity check: verify every stored non-deleted clause is satisfied by current model.
    pub fn verify_model(&self) -> bool {
        for cl in &self.clauses {
            if cl.deleted || cl.learned {
                continue;
            }
            let start = cl.start as usize;
            let end = start + cl.len as usize;
            if !self.lit_pool[start..end]
                .iter()
                .any(|&lit| self.lit_val(lit) == 1)
            {
                return false;
            }
        }
        // Also check all inline binary clauses via watch lists.
        for (lit_raw, ws) in self.watches.iter().enumerate() {
            let a = Lit(lit_raw as u32);
            for w in ws {
                if w.cref == BINARY_CREF {
                    if self.lit_val(a) != 1 && self.lit_val(w.blocker) != 1 {
                        return false;
                    }
                }
            }
        }
        true
    }
}

/// Standard 0-indexed MiniSat Luby sequence (1, 1, 2, 1, 1, 2, 4, ...).
fn luby(mut x: u64) -> u64 {
    let mut size = 1u64;
    let mut seq = 0u32;
    while size < x + 1 {
        seq += 1;
        size = 2 * size + 1;
    }
    while size - 1 != x {
        size = (size - 1) >> 1;
        seq -= 1;
        x %= size;
    }
    1u64 << seq
}
