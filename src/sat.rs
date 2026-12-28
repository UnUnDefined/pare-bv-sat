//! High-speed incremental CDCL SAT solver in pure Rust.
//!
//! Features:
//! - Flat u32 literals and contiguous clause literal pool (cache-friendly).
//! - 2-watched literals with blocking literals + inline zero-allocation binary clauses.
//! - 1-UIP conflict analysis with recursive self-subsuming clause minimization.
//! - EVSIDS branching heuristic with an intrusive binary max-heap.
//! - Phase saving, Luby restarts, and LBD-based clause database reduction.
//! - Full incremental solving (`solve_with_assumptions`) and optional RUP/DRAT proof logging.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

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
    used: u8,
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

    fn rebuild(&mut self, activity: &[f64]) {
        let n = self.heap.len();
        for i in (0..(n / 2)).rev() {
            self.sift_down(i, activity);
        }
    }
}

#[derive(Clone)]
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
    bin_qhead: usize,
    qhead: usize,
    best_trail_len: usize,

    // Clause database
    lit_pool: Vec<Lit>,
    clauses: Vec<Clause>,
    bin_watches: Vec<Vec<Watch>>,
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

    // Search/portfolio tuning knobs (default = single-threaded deterministic baseline)
    restart_ema_mult: f64,
    restart_min_conflicts: u64,
    stable_only: bool,
    vivify_interval_init: u64,
    vivify_interval_span: u64,
    vivify_interval_max: u64,
    inproc_interval_init: u64,
    inproc_interval_span: u64,
    stop_flag: Option<Arc<AtomicBool>>,

    // Scratch buffers for analysis (zero per-conflict allocation)
    learnt_buf: Vec<Lit>,
    analyze_stack: Vec<usize>,
    min_temp: Vec<usize>,
    orig_clauses_record: Option<Vec<Vec<Lit>>>,
    proof: Option<DratProof>,
    lrat: Option<LratState>,

    // Certified BVE state (empty unless `bve_lrat` runs; zero overhead otherwise).
    bve_eliminated: Vec<bool>,
    bve_stack: Vec<(usize, Vec<Vec<Lit>>)>,
    protected_vars: Vec<bool>,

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
            bin_qhead: 0,
            qhead: 0,
            best_trail_len: 0,
            lit_pool: Vec::with_capacity(num_clauses_hint * 3),
            clauses: Vec::with_capacity(num_clauses_hint),
            bin_watches: Vec::with_capacity(num_vars_hint * 2),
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
            restart_ema_mult: 0.85,
            restart_min_conflicts: 25,
            stable_only: false,
            vivify_interval_init: 1_500,
            vivify_interval_span: 2_000,
            vivify_interval_max: 8_000,
            inproc_interval_init: 6_000,
            inproc_interval_span: 6_000,
            stop_flag: None,
            learnt_buf: Vec::with_capacity(64),
            analyze_stack: Vec::with_capacity(64),
            min_temp: Vec::with_capacity(64),
            orig_clauses_record: None,
            proof: None,
            lrat: None,
            bve_eliminated: Vec::new(),
            bve_stack: Vec::new(),
            protected_vars: Vec::new(),
            stats: SolveStats::default(),
        }
    }

    pub fn set_protected_vars(&mut self, protected: &[bool]) {
        self.protected_vars = protected.to_vec();
    }

    pub fn set_stop_flag(&mut self, flag: Option<Arc<AtomicBool>>) {
        self.stop_flag = flag;
    }

    /// Apply diverse search heuristics for parallel certified portfolio worker `worker_id`.
    /// `worker_id == 0` retains the exact single-threaded default configuration.
    pub fn configure_portfolio_worker(&mut self, worker_id: usize) {
        match worker_id {
            0 => {}
            1 => {
                for p in &mut self.saved_phase {
                    *p = !*p;
                }
                for p in &mut self.best_phase {
                    *p = !*p;
                }
                self.var_decay = 0.92;
                let base = self.var_inc.max(1.0);
                let mut rng = 0x9E37_79B9_7F4A_7C15u64;
                for v in 0..self.num_vars {
                    rng = rng.wrapping_add(0x9E37_79B9_7F4A_7C15);
                    let mut z = rng;
                    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
                    z ^= z >> 31;
                    let frac = ((z & 0xFFFF) as f64) / 65536.0;
                    self.activity[v] += base * 1e-3 * frac;
                }
                self.heap.rebuild(&self.activity);
            }
            2 => {
                self.restart_ema_mult = 0.95;
                self.restart_min_conflicts = 12;
                self.vivify_interval_init = 500;
                self.vivify_interval_span = 1_000;
                self.vivify_interval_max = 3_000;
                self.inproc_interval_init = 2_500;
                self.inproc_interval_span = 3_000;
                self.var_decay = 0.90;
            }
            _ => {
                self.stable_only = true;
                self.var_decay = 0.98;
                for (i, p) in self.saved_phase.iter_mut().enumerate() {
                    if (i & 1) == 0 {
                        *p = !*p;
                    }
                }
            }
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
        self.bin_watches.resize_with(self.num_vars * 2, Vec::new);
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

    /// Log a RUP lemma without attaching it to the SAT database.
    pub(crate) fn log_rup(&mut self, lits: &[Lit], hints: &[u64]) -> u64 {
        self.lrat.as_mut().expect("LRAT enabled").log_add(lits, hints)
    }

    /// Continue a scratch proof on a fresh solver before loading original clauses.
    pub(crate) fn resume_lrat(&mut self, state: LratState) {
        debug_assert!(self.clauses.is_empty() && self.lrat.is_none());
        debug_assert_eq!(self.num_vars, state.num_vars as usize);
        self.lrat = Some(state);
    }

    pub fn take_lrat(&mut self) -> Option<LratState> {
        self.lrat.take()
    }

    /// Load a normalized gate before any root assertions. Gate inputs
    /// and the fresh output are distinct, with no level-zero assignments.
    pub(crate) fn add_gate(&mut self, cid: u64, clause: &mut [Lit]) {
        debug_assert!(self.trail.is_empty() && (2..=3).contains(&clause.len()));
        clause.sort_unstable();
        debug_assert!(clause.windows(2).all(|w| w[0].var() != w[1].var()));
        let cref = self.attach_clause(clause, false, 0);
        if let Some(lrat) = &mut self.lrat {
            debug_assert_eq!(cref as usize, lrat.clause_ids.len());
            lrat.clause_ids.push(cid);
        }
    }

    /// Attach a clause with an existing 1-based LRAT ID, either an original
    /// or a lemma previously derived with `log_rup`.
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

    /// Incrementally append `new_clauses` as original clauses `orig_base + 1 ..= orig_base + new_clauses.len()`
    /// onto a pre-loaded base `SatSolver` that already holds clauses `1..=orig_base` (and any
    /// base-derived LRAT clauses/units). Shifts base-derived IDs by `+new_clauses.len()` so
    /// the resulting `EVIS-CERT-v1` proof is bit-valid against the combined `1..=orig_base+delta` CNF!
    pub fn append_orig_clauses_lrat(
        &mut self,
        orig_base: u64,
        new_clauses: &[&[Lit]],
    ) -> Result<bool, crate::lrat::CertFinishError> {
        debug_assert!(self.lrat.is_some());
        self.cancel_until(0);
        let delta = new_clauses.len() as u64;
        if delta == 0 {
            return Ok(self.ok);
        }
        self.lrat
            .as_mut()
            .unwrap()
            .shift_derived_ids(orig_base, delta)?;
        if !self.ok {
            return Ok(false);
        }
        for (i, cl) in new_clauses.iter().enumerate() {
            if !self.add_orig_clause_lrat(orig_base + 1 + (i as u64), cl) {
                return Ok(false);
            }
        }
        Ok(true)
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
        self.bin_watches.push(Vec::new());
        self.bin_watches.push(Vec::new());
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
        self.bin_qhead = self.trail.len();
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
                    self.bin_watches[a.0 as usize].push(Watch {
                        blocker: b,
                        cref: BINARY_CREF,
                    });
                    self.bin_watches[b.0 as usize].push(Watch {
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
                self.bin_watches[a.0 as usize].push(Watch {
                    blocker: b,
                    cref: BINARY_CREF,
                });
                self.bin_watches[b.0 as usize].push(Watch {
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
            used: 0,
        });
        let a = lits[0];
        let b = lits[1];
        if lits.len() == 2 {
            let wcref = cref | WATCH_BINARY_BIT;
            self.bin_watches[a.0 as usize].push(Watch { blocker: b, cref: wcref });
            self.bin_watches[b.0 as usize].push(Watch { blocker: a, cref: wcref });
        } else {
            self.watches[a.0 as usize].push(Watch { blocker: b, cref });
            self.watches[b.0 as usize].push(Watch { blocker: a, cref });
        }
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
        if cl.lbd <= 3 {
            cl.used = 1;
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
        while self.bin_qhead < self.trail.len() || self.qhead < self.trail.len() {
            // Binary-first BCP (Kissat/CaDiCaL): exhaust all zero-RAM-fetch binary implications
            // and binary conflicts before touching any long clause in `self.clauses` / `lit_pool`.
            while self.bin_qhead < self.trail.len() {
                let p = self.trail[self.bin_qhead];
                self.bin_qhead += 1;
                self.stats.propagations += 1;

                let false_lit = p.neg();
                let widx = false_lit.0 as usize;
                let blen = self.bin_watches[widx].len();
                for bi in 0..blen {
                    let w = self.bin_watches[widx][bi];
                    let val = self.lit_val(w.blocker);
                    if val == 1 {
                        continue;
                    }
                    if w.cref == BINARY_CREF {
                        if val == -1 {
                            self.bin_qhead = self.trail.len();
                            self.qhead = self.trail.len();
                            return Some(Conflict::Binary(false_lit, w.blocker));
                        }
                        self.enqueue(w.blocker, REASON_BINARY_BIT | false_lit.0);
                    } else {
                        let real_cref = w.cref & !WATCH_BINARY_BIT;
                        if val == -1 {
                            if self.lrat.is_some() && self.decision_level() == 0 {
                                self.lrat_log_l0_conflict(real_cref);
                            }
                            self.bin_qhead = self.trail.len();
                            self.qhead = self.trail.len();
                            return Some(Conflict::Clause(real_cref));
                        }
                        self.enqueue(w.blocker, real_cref);
                    }
                }
            }

            if self.qhead >= self.trail.len() {
                break;
            }
            let p = self.trail[self.qhead];
            self.qhead += 1;

            let false_lit = p.neg();
            let widx = false_lit.0 as usize;
            if self.watches[widx].is_empty() {
                continue;
            }

            // Take long-clause watch list temporarily to avoid borrow conflicts while moving watches.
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
                self.bin_qhead = self.trail.len();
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
    pub(crate) fn lrat_ensure_l0_unit(&mut self, var: usize) -> u64 {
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

        let (res_vars, l0_vars, stamp) = {
            let lrat = self.lrat.as_mut().unwrap();
            let trail_pos = &lrat.trail_pos;
            // Prefix from 1-UIP is strictly reverse-sorted; reversing gives driftsort a long sorted run!
            lrat.res_vars.reverse();
            lrat.res_vars.sort_unstable_by_key(|&v| trail_pos[v]);
            lrat.res_vars.dedup();
            let res_vars = std::mem::take(&mut lrat.res_vars);
            let l0_vars = std::mem::take(&mut lrat.l0_vars);
            let stamp = lrat.next_l0_stamp();
            lrat.hint_buf.clear();
            (res_vars, l0_vars, stamp)
        };

        // 1. Collect all unique level-0 unit clause IDs already recorded during 1-UIP & minimization.
        for &v in &l0_vars {
            self.lrat_push_l0_unit(v, stamp);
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
        lrat.l0_vars = l0_vars;
        new_id
    }

    fn lrat_log_failed_lit(&mut self, probe_lit: Lit, ccref: u32) -> u64 {
        self.lrat_log_probe_clause(ccref, &[probe_lit.neg()])
    }

    /// Walk the level-one reasons once, stopping at the variables in the
    /// derived clause. Emit root units first, then reasons in trail order.
    fn lrat_log_probe_clause(&mut self, ccref: u32, clause: &[Lit]) -> u64 {
        let stamp = self.next_seen_stamp();
        self.analyze_stack.clear();
        for lit in clause {
            self.seen[lit.var()] = stamp;
        }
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
        let new_id = lrat.log_add(clause, &hints);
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

        // Avoid emitting a duplicate binary clause if `r_p2` is already `{!p1, !p2}`.
        if r_len == 2 {
            let a = self.lit_pool[r_start];
            let b = self.lit_pool[r_start + 1];
            if (a == p2.neg() && b == p1.neg()) || (a == p1.neg() && b == p2.neg()) {
                return None;
            }
        }

        Some(self.lrat_log_probe_clause(r_p2, &[p1.neg(), p2.neg()]))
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
                    self.reconstruct_bve_model();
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
                    for &mv in std::iter::once(&lit.var()).chain(self.min_temp.iter()) {
                        let r = self.reason[mv];
                        debug_assert!(r != REASON_DECISION && (r & REASON_BINARY_BIT) == 0);
                        let rs = self.clauses[r as usize].start as usize;
                        let re = rs + self.clauses[r as usize].len as usize;
                        for idx in rs..re {
                            let qv = self.lit_pool[idx].var();
                            if self.level[qv] == 0 {
                                lrat.l0_vars.push(qv);
                            }
                        }
                    }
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
        let lrat_cap = if self.lrat.is_some() {
            if self.num_vars <= 8_000 { 20 } else { 4 }
        } else {
            usize::MAX
        };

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
        for (idx, cl) in self.clauses.iter_mut().enumerate() {
            if !cl.learned || cl.deleted || cl.len <= 2 || cl.lbd <= 2 || locked[idx] {
                continue;
            }
            if cl.lbd <= 3 && cl.used > 0 {
                cl.used -= 1;
                continue;
            }
            candidates.push(idx);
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
        if to_remove > 0 {
            self.scrub_deleted_watches();
        }
        self.max_learnts *= 1.15;
    }

    #[inline]
    pub fn is_eliminated(&self, var: usize) -> bool {
        self.bve_eliminated.get(var).copied().unwrap_or(false)
    }

    /// Collect all known variable equivalences `(v1_1based, v2_1based, inverted)` from
    /// `bve_stack` (ELS contractions) and active binary clauses in `self.clauses`.
    pub fn collect_known_equivalences(&self) -> Vec<(usize, usize, bool)> {
        let mut out = Vec::new();
        for (v0, saved) in &self.bve_stack {
            if saved.len() == 2 && saved[0].len() == 2 && saved[1].len() == 2 {
                let pv = Lit::pos(*v0);
                let c0 = &saved[0];
                let c1 = &saved[1];
                if c0[0] == pv.neg() && c1[0] == pv && c0[1] == c1[1].neg() && c0[1].var() != *v0 {
                    out.push((*v0 + 1, c0[1].var() + 1, c0[1].is_neg()));
                }
            }
        }
        let mut edges: Vec<(u32, u32)> = Vec::new();
        for cl in &self.clauses {
            if cl.deleted || cl.len != 2 {
                continue;
            }
            let s = cl.start as usize;
            let a = self.lit_pool[s];
            let b = self.lit_pool[s + 1];
            if self.lit_val(a) != 0 || self.lit_val(b) != 0 {
                continue;
            }
            edges.push((a.neg().0, b.0));
            edges.push((b.neg().0, a.0));
        }
        if !edges.is_empty() {
            edges.sort_unstable();
            edges.dedup();
            for &(u, v) in &edges {
                if u < v && edges.binary_search(&(v, u)).is_ok() {
                    let lu = Lit(u);
                    let lv = Lit(v);
                    if lu.var() != lv.var() {
                        out.push((lu.var() + 1, lv.var() + 1, lu.is_neg() ^ lv.is_neg()));
                    }
                }
            }
        }
        out
    }

    fn reconstruct_bve_model(&mut self) {
        if self.bve_stack.is_empty() {
            return;
        }
        for (v, clauses) in self.bve_stack.iter().rev() {
            let v = *v;
            self.assigns[v] = -1;
            let mut falsified = false;
            for cl in clauses {
                if !cl.iter().any(|&lit| self.lit_val(lit) == 1) {
                    falsified = true;
                    break;
                }
            }
            if falsified {
                self.assigns[v] = 1;
            }
        }
    }

    /// Ensure every variable on the level-0 trail has a materialized LRAT unit ID and no longer
    /// holds a `reason` reference to any clause in `self.clauses` (safe to delete clauses after).
    fn lrat_materialize_all_l0_units(&mut self) {
        debug_assert_eq!(self.decision_level(), 0);
        if self.lrat.is_none() {
            return;
        }
        let n = self.trail.len();
        for i in 0..n {
            let v = self.trail[i].var();
            if self.lrat.as_ref().unwrap().unit_id[v] == 0 {
                self.lrat_ensure_l0_unit(v);
            }
            self.reason[v] = REASON_DECISION;
        }
    }

    /// Delete clause `cref`, removing binary watches immediately so `propagate()` never fires it.
    fn delete_clause_lrat(&mut self, cref: u32, del_batch: &mut Vec<u64>) {
        let idx = cref as usize;
        if self.clauses[idx].deleted {
            return;
        }
        let is_learned = self.clauses[idx].learned;
        let len = self.clauses[idx].len as usize;
        let start = self.clauses[idx].start as usize;
        self.clauses[idx].deleted = true;
        if is_learned {
            self.num_learnts_active = self.num_learnts_active.saturating_sub(1);
        }
        if len == 2 {
            let a = self.lit_pool[start];
            let b = self.lit_pool[start + 1];
            let bin_wcref = cref | WATCH_BINARY_BIT;
            self.bin_watches[a.0 as usize].retain(|w| w.cref != bin_wcref);
            self.bin_watches[b.0 as usize].retain(|w| w.cref != bin_wcref);
        }
        if let Some(ref mut lrat) = self.lrat {
            let cid = lrat.clause_ids[idx];
            if cid != 0 {
                del_batch.push(cid);
                lrat.clause_ids[idx] = 0;
            }
        }
    }

    fn scrub_deleted_watches(&mut self) {
        let clauses = &self.clauses;
        for ws in &mut self.bin_watches {
            ws.retain(|w| {
                if w.cref == BINARY_CREF {
                    true
                } else {
                    let real = (w.cref & !WATCH_BINARY_BIT) as usize;
                    !clauses[real].deleted
                }
            });
        }
        for ws in &mut self.watches {
            ws.retain(|w| !clauses[w.cref as usize].deleted);
        }
    }

    fn lrat_flush_deletes(&mut self, del_batch: &mut Vec<u64>) {
        if del_batch.is_empty() {
            return;
        }
        if let Some(ref mut lrat) = self.lrat {
            lrat.log_delete_batch(del_batch);
        }
        del_batch.clear();
    }

    /// Log a pure-RUP clause with LRAT hints, attaching it (or propagating if unit/empty).
    /// Returns `Ok(Some(cref))` for length >= 2, `Ok(None)` for unit, `Err(())` on level-0 UNSAT.
    fn lrat_add_derived(
        &mut self,
        lits: &[Lit],
        hints: &[u64],
        learned: bool,
        lbd: u32,
    ) -> Result<Option<u32>, ()> {
        debug_assert_eq!(self.decision_level(), 0);
        match lits.len() {
            0 => {
                self.lrat.as_mut().unwrap().log_add(&[], hints);
                self.ok = false;
                Err(())
            }
            1 => {
                let u = lits[0];
                let new_id = self.lrat.as_mut().unwrap().log_add(&[u], hints);
                match self.lit_val(u) {
                    -1 => {
                        let existing = self.lrat_ensure_l0_unit(u.var());
                        self.lrat.as_mut().unwrap().log_add(&[], &[existing, new_id]);
                        self.ok = false;
                        Err(())
                    }
                    1 => Ok(None),
                    _ => {
                        self.lrat.as_mut().unwrap().unit_id[u.var()] = new_id;
                        self.enqueue(u, REASON_DECISION);
                        if self.propagate().is_some() {
                            self.ok = false;
                            return Err(());
                        }
                        self.lrat_materialize_all_l0_units();
                        Ok(None)
                    }
                }
            }
            _ => {
                let new_id = self.lrat.as_mut().unwrap().log_add(lits, hints);
                let eff_lbd = if learned { lbd.min(lits.len() as u32) } else { lbd };
                let cref = self.attach_clause(lits, learned, eff_lbd);
                let lrat = self.lrat.as_mut().unwrap();
                debug_assert_eq!(lrat.clause_ids.len(), cref as usize);
                lrat.clause_ids.push(new_id);
                Ok(Some(cref))
            }
        }
    }

    /// Specialized BCP for vivification that ignores clause `skip_cref` without touching `propagate()`.
    fn propagate_ignoring(&mut self, skip_cref: u32) -> Option<Conflict> {
        let skip_bin = skip_cref | WATCH_BINARY_BIT;
        let mut conflict = None;
        while self.bin_qhead < self.trail.len() || self.qhead < self.trail.len() {
            while self.bin_qhead < self.trail.len() {
                let p = self.trail[self.bin_qhead];
                self.bin_qhead += 1;
                self.stats.propagations += 1;

                let false_lit = p.neg();
                let widx = false_lit.0 as usize;
                let blen = self.bin_watches[widx].len();
                for bi in 0..blen {
                    let w = self.bin_watches[widx][bi];
                    if w.cref == skip_bin {
                        continue;
                    }
                    let val = self.lit_val(w.blocker);
                    if val == 1 {
                        continue;
                    }
                    if w.cref == BINARY_CREF {
                        if val == -1 {
                            self.bin_qhead = self.trail.len();
                            self.qhead = self.trail.len();
                            return Some(Conflict::Binary(false_lit, w.blocker));
                        }
                        self.enqueue(w.blocker, REASON_BINARY_BIT | false_lit.0);
                    } else {
                        let real_cref = w.cref & !WATCH_BINARY_BIT;
                        if val == -1 {
                            self.bin_qhead = self.trail.len();
                            self.qhead = self.trail.len();
                            return Some(Conflict::Clause(real_cref));
                        }
                        self.enqueue(w.blocker, real_cref);
                    }
                }
            }

            if self.qhead >= self.trail.len() {
                break;
            }
            let p = self.trail[self.qhead];
            self.qhead += 1;

            let false_lit = p.neg();
            let widx = false_lit.0 as usize;
            if self.watches[widx].is_empty() {
                continue;
            }
            let mut ws = std::mem::take(&mut self.watches[widx]);
            let mut i = 0usize;
            let mut j = 0usize;
            let len = ws.len();

            while i < len {
                let w = ws[i];
                i += 1;

                if w.cref == skip_cref {
                    ws[j] = w;
                    j += 1;
                    continue;
                }
                if self.lit_val(w.blocker) == 1 {
                    ws[j] = w;
                    j += 1;
                    continue;
                }

                let cref = w.cref as usize;
                let cl = &self.clauses[cref];
                if cl.deleted {
                    continue;
                }
                let start = cl.start as usize;
                let clen = cl.len as usize;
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
                ws[j] = new_w;
                j += 1;
                let fval = self.lit_val(first);
                if fval == -1 {
                    conflict = Some(Conflict::Clause(w.cref));
                    break;
                } else if fval == 0 {
                    self.enqueue(first, w.cref);
                }
            }
            while i < len {
                ws[j] = ws[i];
                i += 1;
                j += 1;
            }
            ws.truncate(j);
            self.watches[widx] = ws;
            if conflict.is_some() {
                self.bin_qhead = self.trail.len();
                self.qhead = self.trail.len();
                return conflict;
            }
        }
        None
    }

    #[inline]
    fn clause_sig(lits: &[Lit]) -> u64 {
        let mut s = 0u64;
        for &l in lits {
            s |= 1u64 << (l.var() & 63);
        }
        s
    }

    /// Level-0 pure-RUP certified subsumption (`A ⊆ B` -> delete `B`) and self-subsuming
    /// resolution (`{p} ∪ R`, `{!p} ∪ R ∪ S` -> derive `R ∪ S` with 2 hints `[A, B]`, delete `B`).
    /// Returns `false` if UNSAT is proved at level 0.
    pub fn subsume_and_strengthen_lrat(
        &mut self,
        max_checks: usize,
        deadline: Option<std::time::Instant>,
    ) -> bool {
        debug_assert!(self.lrat.is_some());
        self.cancel_until(0);
        if !self.ok {
            return false;
        }
        if self.lrat.as_ref().is_some_and(|l| l.budget_exceeded) {
            return true;
        }
        self.lrat_materialize_all_l0_units();

        let mut del_batch: Vec<u64> = Vec::with_capacity(64);
        let mut clean_buf: Vec<Lit> = Vec::with_capacity(16);
        let mut hints: Vec<u64> = Vec::with_capacity(16);

        // Pass 1: Clean level-0 satisfied clauses and falsified literals from active clauses.
        let init_len = self.clauses.len();
        for cref in 0..init_len {
            if self.clauses[cref].deleted {
                continue;
            }
            let start = self.clauses[cref].start as usize;
            let end = start + self.clauses[cref].len as usize;
            let learned = self.clauses[cref].learned;
            let lbd = self.clauses[cref].lbd;
            let old_cid = self.lrat.as_ref().unwrap().clause_ids[cref];
            if old_cid == 0 {
                continue;
            }

            let mut sat_l0 = false;
            let mut has_false_l0 = false;
            for idx in start..end {
                let v = self.lit_val(self.lit_pool[idx]);
                if v == 1 {
                    sat_l0 = true;
                    break;
                }
                if v == -1 {
                    has_false_l0 = true;
                }
            }
            if sat_l0 {
                self.delete_clause_lrat(cref as u32, &mut del_batch);
                continue;
            }
            if has_false_l0 {
                clean_buf.clear();
                hints.clear();
                let stamp = self.lrat.as_mut().unwrap().next_l0_stamp();
                for idx in start..end {
                    let lit = self.lit_pool[idx];
                    if self.lit_val(lit) == -1 {
                        let v = lit.var();
                        let lrat = self.lrat.as_mut().unwrap();
                        if lrat.l0_seen[v] != stamp {
                            lrat.l0_seen[v] = stamp;
                            hints.push(lrat.unit_id[v]);
                        }
                    } else {
                        clean_buf.push(lit);
                    }
                }
                hints.push(old_cid);
                let add_res = self.lrat_add_derived(&clean_buf, &hints, learned, lbd);
                self.delete_clause_lrat(cref as u32, &mut del_batch);
                if add_res.is_err() {
                    return false;
                }
            }
        }
        self.lrat_flush_deletes(&mut del_batch);

        // Pass 2: Build occurrence lists & 64-bit signatures for active clauses up to len 16.
        let n_clauses = self.clauses.len();
        let mut occ: Vec<Vec<u32>> = vec![Vec::new(); self.num_vars * 2];
        let mut sigs: Vec<u64> = vec![0; n_clauses];
        let mut short_cands: Vec<u32> = Vec::new();
        for cref in 0..n_clauses {
            let cl = &self.clauses[cref];
            if cl.deleted || cl.len < 2 || cl.len > 16 {
                continue;
            }
            let start = cl.start as usize;
            let end = start + cl.len as usize;
            let sig = Self::clause_sig(&self.lit_pool[start..end]);
            sigs[cref] = sig;
            for idx in start..end {
                occ[self.lit_pool[idx].0 as usize].push(cref as u32);
            }
            if cl.len <= 8 {
                short_cands.push(cref as u32);
            }
        }

        short_cands.sort_unstable_by_key(|&c| self.clauses[c as usize].len);

        let mut checks = 0usize;
        let mut a_lits: Vec<Lit> = Vec::with_capacity(8);
        let mut new_b_lits: Vec<Lit> = Vec::with_capacity(16);

        for &a_cref in &short_cands {
            if checks >= max_checks {
                break;
            }
            if (checks & 255) == 0 {
                if self.lrat.as_ref().is_some_and(|l| l.budget_exceeded)
                    || self
                        .stop_flag
                        .as_ref()
                        .is_some_and(|f| f.load(Ordering::Relaxed))
                {
                    break;
                }
                if let Some(dl) = deadline {
                    if std::time::Instant::now() >= dl {
                        break;
                    }
                }
            }
            let a_idx = a_cref as usize;
            if self.clauses[a_idx].deleted {
                continue;
            }
            let a_cid = self.lrat.as_ref().unwrap().clause_ids[a_idx];
            if a_cid == 0 {
                continue;
            }
            let a_start = self.clauses[a_idx].start as usize;
            let a_len = self.clauses[a_idx].len as usize;
            a_lits.clear();
            let mut a_valid = true;
            for idx in a_start..(a_start + a_len) {
                let l = self.lit_pool[idx];
                if self.lit_val(l) != 0 {
                    a_valid = false;
                    break;
                }
                a_lits.push(l);
            }
            if !a_valid {
                continue;
            }
            let a_sig = sigs[a_idx];

            // 2a. Forward subsumption using least-frequent literal of A.
            let min_lit = *a_lits
                .iter()
                .min_by_key(|&&l| occ[l.0 as usize].len())
                .unwrap();
            let cand_list_len = occ[min_lit.0 as usize].len().min(64);
            for k in 0..cand_list_len {
                let b_cref = occ[min_lit.0 as usize][k];
                if b_cref == a_cref {
                    continue;
                }
                let b_idx = b_cref as usize;
                if self.clauses[b_idx].deleted || (self.clauses[b_idx].len as usize) < a_len {
                    continue;
                }
                if (a_sig & !sigs[b_idx]) != 0 {
                    continue;
                }
                checks += 1;
                let b_start = self.clauses[b_idx].start as usize;
                let b_end = b_start + self.clauses[b_idx].len as usize;
                let b_slice = &self.lit_pool[b_start..b_end];
                if a_lits.iter().all(|l| b_slice.contains(l)) {
                    if !self.clauses[b_idx].learned && self.clauses[a_idx].learned {
                        self.clauses[a_idx].learned = false;
                        self.num_learnts_active = self.num_learnts_active.saturating_sub(1);
                    }
                    self.delete_clause_lrat(b_cref, &mut del_batch);
                }
            }

            // 2b. Self-subsuming resolution (`A = {p} ∪ R`, `B = {!p} ∪ R ∪ S` -> `B' = R ∪ S`).
            if a_len <= 4 {
                for pi in 0..a_lits.len() {
                    let p = a_lits[pi];
                    let neg_p = p.neg();
                    let neg_list_len = occ[neg_p.0 as usize].len().min(64);
                    let mut r_sig = 0u64;
                    for (qi, &q) in a_lits.iter().enumerate() {
                        if qi != pi {
                            r_sig |= 1u64 << (q.var() & 63);
                        }
                    }
                    for k in 0..neg_list_len {
                        let b_cref = occ[neg_p.0 as usize][k];
                        let b_idx = b_cref as usize;
                        if b_cref == a_cref
                            || self.clauses[b_idx].deleted
                            || (self.clauses[b_idx].len as usize) < a_len
                        {
                            continue;
                        }
                        if (r_sig & !sigs[b_idx]) != 0 {
                            continue;
                        }
                        let b_cid = self.lrat.as_ref().unwrap().clause_ids[b_idx];
                        if b_cid == 0 {
                            continue;
                        }
                        checks += 1;
                        let b_start = self.clauses[b_idx].start as usize;
                        let b_end = b_start + self.clauses[b_idx].len as usize;
                        let b_slice = &self.lit_pool[b_start..b_end];
                        let mut matches = true;
                        for (qi, &q) in a_lits.iter().enumerate() {
                            if qi != pi && !b_slice.contains(&q) {
                                matches = false;
                                break;
                            }
                        }
                        if !matches {
                            continue;
                        }
                        let b_learned = self.clauses[b_idx].learned;
                        let b_lbd = self.clauses[b_idx].lbd;
                        new_b_lits.clear();
                        hints.clear();
                        let stamp = self.lrat.as_mut().unwrap().next_l0_stamp();
                        let mut sat_l0 = false;
                        for idx in b_start..b_end {
                            let bl = self.lit_pool[idx];
                            if bl == neg_p {
                                continue;
                            }
                            let lv = self.lit_val(bl);
                            if lv == 1 {
                                sat_l0 = true;
                                break;
                            }
                            if lv == -1 {
                                let v = bl.var();
                                let lrat = self.lrat.as_mut().unwrap();
                                if lrat.l0_seen[v] != stamp {
                                    lrat.l0_seen[v] = stamp;
                                    hints.push(lrat.unit_id[v]);
                                }
                            } else {
                                new_b_lits.push(bl);
                            }
                        }
                        if sat_l0 {
                            self.delete_clause_lrat(b_cref, &mut del_batch);
                            continue;
                        }
                        let mut a_still_ok = true;
                        for &al in &a_lits {
                            let lv = self.lit_val(al);
                            if lv == 1 {
                                a_still_ok = false;
                                break;
                            }
                            if lv == -1 {
                                let v = al.var();
                                let lrat = self.lrat.as_mut().unwrap();
                                if lrat.l0_seen[v] != stamp {
                                    lrat.l0_seen[v] = stamp;
                                    hints.push(lrat.unit_id[v]);
                                }
                            }
                        }
                        if !a_still_ok {
                            break;
                        }
                        hints.push(a_cid);
                        hints.push(b_cid);
                        let add_res =
                            self.lrat_add_derived(&new_b_lits, &hints, b_learned, b_lbd);
                        self.delete_clause_lrat(b_cref, &mut del_batch);
                        match add_res {
                            Err(()) => return false,
                            Ok(Some(new_cref)) => {
                                let nsig = Self::clause_sig(&new_b_lits);
                                if sigs.len() <= new_cref as usize {
                                    sigs.resize(new_cref as usize + 1, 0);
                                }
                                sigs[new_cref as usize] = nsig;
                                for &nl in &new_b_lits {
                                    occ[nl.0 as usize].push(new_cref);
                                }
                            }
                            Ok(None) => {}
                        }
                        if del_batch.len() >= 64 {
                            self.lrat_flush_deletes(&mut del_batch);
                        }
                    }
                    if self.clauses[a_idx].deleted {
                        break;
                    }
                }
            }
        }

        self.lrat_flush_deletes(&mut del_batch);
        self.scrub_deleted_watches();
        true
    }

    /// Level-0 pure-RUP certified Equivalent Literal Substitution (ELS) via Tarjan SCC on
    /// active binary clauses (`a -> b` iff `[!a, b]`).
    ///
    /// For every non-trivial SCC `{l_0, l_1, ...}`, picks canonical representative `rep` (preferring
    /// protected primary input variables), derives direct binary equivalences `[!l, rep]` / `[l, !rep]`
    /// along the SCC paths using pure RUP hints (`+0` new checker rules), substitutes `l -> rep`
    /// in every active clause with 2-hint pure RUP `[cid(C), cid(bin)]`, saves the equivalence on
    /// `bve_stack` for exact SAT model reconstruction, and eliminates `l.var()`!
    /// Returns `false` if a contradictory SCC (`v` and `!v` equivalent) proves level-0 UNSAT.
    pub fn els_lrat(
        &mut self,
        protected_vars: &[bool],
        deadline: Option<std::time::Instant>,
    ) -> (bool, usize) {
        debug_assert!(self.lrat.is_some());
        self.cancel_until(0);
        if !self.ok {
            return (false, 0);
        }
        if self.lrat.as_ref().is_some_and(|l| l.budget_exceeded) {
            return (true, 0);
        }
        self.lrat_materialize_all_l0_units();
        if self.bve_eliminated.len() < self.num_vars {
            self.bve_eliminated.resize(self.num_vars, false);
        }

        let num_lits = self.num_vars * 2;
        // Build directed binary implication graph: `[a, b]` => `!a -> b` and `!b -> a`,
        // storing `(target_lit, clause_id)`.
        let mut adj: Vec<Vec<(u32, u64)>> = vec![Vec::new(); num_lits];
        let mut has_any_bin = false;
        for (cref, cl) in self.clauses.iter().enumerate() {
            if cl.deleted || cl.len != 2 {
                continue;
            }
            let cid = self.lrat.as_ref().unwrap().clause_ids[cref];
            if cid == 0 {
                continue;
            }
            let s = cl.start as usize;
            let a = self.lit_pool[s];
            let b = self.lit_pool[s + 1];
            if self.lit_val(a) != 0 || self.lit_val(b) != 0 {
                continue;
            }
            if self.bve_eliminated[a.var()] || self.bve_eliminated[b.var()] {
                continue;
            }
            adj[a.neg().0 as usize].push((b.0, cid));
            adj[b.neg().0 as usize].push((a.0, cid));
            has_any_bin = true;
        }
        if !has_any_bin {
            return (true, 0);
        }

        // Iterative Tarjan SCC over `0..num_lits`.
        let mut index = vec![u32::MAX; num_lits];
        let mut lowlink = vec![0u32; num_lits];
        let mut on_stack = vec![false; num_lits];
        let mut tarjan_stack: Vec<u32> = Vec::with_capacity(256);
        let mut dfs_stack: Vec<(u32, usize)> = Vec::with_capacity(256);
        let mut scc_id = vec![u32::MAX; num_lits];
        let mut sccs: Vec<Vec<u32>> = Vec::new();
        let mut next_idx: u32 = 0;

        for start in 0..num_lits {
            if adj[start].is_empty() || index[start] != u32::MAX {
                continue;
            }
            index[start] = next_idx;
            lowlink[start] = next_idx;
            next_idx += 1;
            tarjan_stack.push(start as u32);
            on_stack[start] = true;
            dfs_stack.push((start as u32, 0));

            while let Some((u, ei)) = dfs_stack.last_mut() {
                let uu = *u as usize;
                if *ei < adj[uu].len() {
                    let v = adj[uu][*ei].0 as usize;
                    *ei += 1;
                    if index[v] == u32::MAX {
                        index[v] = next_idx;
                        lowlink[v] = next_idx;
                        next_idx += 1;
                        tarjan_stack.push(v as u32);
                        on_stack[v] = true;
                        dfs_stack.push((v as u32, 0));
                    } else if on_stack[v] {
                        if index[v] < lowlink[uu] {
                            lowlink[uu] = index[v];
                        }
                    }
                } else {
                    let finished = uu;
                    dfs_stack.pop();
                    if let Some(&(parent, _)) = dfs_stack.last() {
                        let pu = parent as usize;
                        if lowlink[finished] < lowlink[pu] {
                            lowlink[pu] = lowlink[finished];
                        }
                    }
                    if lowlink[finished] == index[finished] {
                        let cid = sccs.len() as u32;
                        let mut comp = Vec::new();
                        loop {
                            let w = tarjan_stack.pop().unwrap() as usize;
                            on_stack[w] = false;
                            scc_id[w] = cid;
                            comp.push(w as u32);
                            if w == finished {
                                break;
                            }
                        }
                        sccs.push(comp);
                    }
                }
            }
        }

        // Helper: BFS shortest path `src -> dst` in `adj`, returning sequence of binary clause IDs.
        let find_path_cids = |src: u32, dst: u32| -> Option<Vec<u64>> {
            if src == dst {
                return Some(Vec::new());
            }
            let mut prev: std::collections::HashMap<u32, (u32, u64)> =
                std::collections::HashMap::new();
            let mut q = std::collections::VecDeque::new();
            prev.insert(src, (u32::MAX, 0));
            q.push_back(src);
            while let Some(u) = q.pop_front() {
                for &(v, cid) in &adj[u as usize] {
                    if !prev.contains_key(&v) {
                        prev.insert(v, (u, cid));
                        if v == dst {
                            let mut cids = Vec::new();
                            let mut cur = dst;
                            while cur != src {
                                let (p, pcid) = prev[&cur];
                                cids.push(pcid);
                                cur = p;
                            }
                            cids.reverse();
                            return Some(cids);
                        }
                        q.push_back(v);
                    }
                }
            }
            None
        };

        // Map each replaced literal `old_lit` -> `(rep_lit, cid_old_implies_rep, cid_rep_implies_old)`.
        // Here `cid_old_implies_rep` is `[!old_lit, rep_lit]`, `cid_rep_implies_old` is `[!rep_lit, old_lit]`.
        let mut subst_map: Vec<(Lit, u64, u64)> = vec![(Lit(u32::MAX), 0, 0); self.num_vars];
        let mut to_elim: Vec<(usize, Lit, u64, u64)> = Vec::new();
        let mut handled_var = vec![false; self.num_vars];

        for comp in &sccs {
            if comp.len() < 2 {
                continue;
            }
            // Check for contradictory SCC (`v` and `!v` in same SCC -> level-0 UNSAT!).
            for &l_raw in comp {
                let l = Lit(l_raw);
                let nl = l.neg();
                if scc_id[nl.0 as usize] == scc_id[l_raw as usize] {
                    // Derive unit `!l` from `l -> !l`, then `l` from `!l -> l`, then empty clause!
                    if let (Some(p1), Some(p2)) =
                        (find_path_cids(l.0, nl.0), find_path_cids(nl.0, l.0))
                    {
                        let u1 = self.lrat.as_mut().unwrap().log_add(&[nl], &p1);
                        let u2 = self.lrat.as_mut().unwrap().log_add(&[l], &p2);
                        self.lrat.as_mut().unwrap().log_add(&[], &[u1, u2]);
                        self.ok = false;
                        return (false, 0);
                    }
                }
            }

            // Pick canonical representative: prefer protected variable, then smallest var index.
            let rep_raw = *comp
                .iter()
                .min_by_key(|&&lr| {
                    let v = Lit(lr).var();
                    let is_prot = protected_vars.get(v).copied().unwrap_or(false);
                    (!is_prot, v)
                })
                .unwrap();
            let rep = Lit(rep_raw);

            for &l_raw in comp {
                if l_raw == rep_raw {
                    continue;
                }
                let l = Lit(l_raw);
                let v = l.var();
                if v == rep.var() || handled_var[v] {
                    continue;
                }
                if protected_vars.get(v).copied().unwrap_or(false) {
                    continue;
                }
                handled_var[v] = true;

                // Ensure direct binary clauses `[!l, rep]` (`l -> rep`) and `[!rep, l]` (`rep -> l`).
                let Some(path_fwd) = find_path_cids(l.0, rep.0) else {
                    continue;
                };
                let Some(path_bwd) = find_path_cids(rep.0, l.0) else {
                    continue;
                };
                let cid_fwd = if path_fwd.len() == 1 {
                    path_fwd[0]
                } else {
                    self.lrat
                        .as_mut()
                        .unwrap()
                        .log_add(&[l.neg(), rep], &path_fwd)
                };
                let cid_bwd = if path_bwd.len() == 1 {
                    path_bwd[0]
                } else {
                    self.lrat
                        .as_mut()
                        .unwrap()
                        .log_add(&[rep.neg(), l], &path_bwd)
                };
                // Normalize polarity so `subst_map[v]` always stores replacement for POSITIVE `Lit::pos(v)`.
                let (pos_rep, cid_pos_to_rep, cid_rep_to_pos) = if !l.is_neg() {
                    (rep, cid_fwd, cid_bwd)
                } else {
                    (rep.neg(), cid_bwd, cid_fwd)
                };
                subst_map[v] = (pos_rep, cid_pos_to_rep, cid_rep_to_pos);
                to_elim.push((v, pos_rep, cid_pos_to_rep, cid_rep_to_pos));
            }
        }

        if to_elim.is_empty() {
            return (true, 0);
        }

        // Substitute every replaced literal across all active clauses!
        // IMPORTANT: Keep `del_batch` buffered until AFTER the loop finishes so every
        // `cid_pos_to_rep` / `cid_rep_to_pos` stays live in the LRAT database for all clauses!
        let mut del_batch: Vec<u64> = Vec::with_capacity(256);
        let mut new_lits: Vec<Lit> = Vec::with_capacity(16);
        let mut l0_part: Vec<u64> = Vec::with_capacity(8);
        let mut bin_part: Vec<u64> = Vec::with_capacity(8);
        let mut hints: Vec<u64> = Vec::with_capacity(16);
        let orig_clause_count = self.clauses.len();
        let mut completed_all = true;

        for cref in 0..orig_clause_count {
            if (cref & 255) == 0 {
                if self.lrat.as_ref().is_some_and(|l| l.budget_exceeded)
                    || self
                        .stop_flag
                        .as_ref()
                        .is_some_and(|f| f.load(Ordering::Relaxed))
                {
                    completed_all = false;
                    break;
                }
                if let Some(dl) = deadline {
                    if std::time::Instant::now() >= dl {
                        completed_all = false;
                        break;
                    }
                }
            }
            if self.clauses[cref].deleted {
                continue;
            }
            let old_cid = self.lrat.as_ref().unwrap().clause_ids[cref];
            if old_cid == 0 {
                continue;
            }
            let start = self.clauses[cref].start as usize;
            let end = start + self.clauses[cref].len as usize;

            let mut touches = false;
            for idx in start..end {
                let v = self.lit_pool[idx].var();
                if subst_map[v].0.0 != u32::MAX {
                    touches = true;
                    break;
                }
            }
            if !touches {
                continue;
            }

            let learned = self.clauses[cref].learned;
            let lbd = self.clauses[cref].lbd;
            new_lits.clear();
            l0_part.clear();
            bin_part.clear();
            hints.clear();
            let stamp = self.lrat.as_mut().unwrap().next_l0_stamp();
            let mut taut_or_sat = false;

            for idx in start..end {
                let lit = self.lit_pool[idx];
                let v = lit.var();
                let mapped = if subst_map[v].0.0 != u32::MAX {
                    let (pos_rep, cid_pos_to_rep, cid_rep_to_pos) = subst_map[v];
                    if !lit.is_neg() {
                        bin_part.push(cid_pos_to_rep);
                        pos_rep
                    } else {
                        bin_part.push(cid_rep_to_pos);
                        pos_rep.neg()
                    }
                } else {
                    lit
                };
                match self.lit_val(mapped) {
                    1 => {
                        taut_or_sat = true;
                        break;
                    }
                    -1 => {
                        let mv = mapped.var();
                        let uid = self.lrat_ensure_l0_unit(mv);
                        let lrat = self.lrat.as_mut().unwrap();
                        if lrat.l0_seen[mv] != stamp {
                            lrat.l0_seen[mv] = stamp;
                            l0_part.push(uid);
                        }
                    }
                    _ => {
                        if new_lits.contains(&mapped.neg()) {
                            taut_or_sat = true;
                            break;
                        }
                        if !new_lits.contains(&mapped) {
                            new_lits.push(mapped);
                        }
                    }
                }
            }

            if taut_or_sat {
                self.delete_clause_lrat(cref as u32, &mut del_batch);
                continue;
            }
            hints.extend_from_slice(&l0_part);
            hints.extend_from_slice(&bin_part);
            hints.push(old_cid);

            let add_res = self.lrat_add_derived(&new_lits, &hints, learned, lbd);
            self.delete_clause_lrat(cref as u32, &mut del_batch);
            if add_res.is_err() {
                return (false, 0);
            }
        }

        let mut count = 0usize;
        if completed_all {
            for (v, pos_rep, _cid_fwd, _cid_bwd) in to_elim {
                if self.assigns[v] == 0 {
                    let pv = Lit::pos(v);
                    self.bve_stack
                        .push((v, vec![vec![pv.neg(), pos_rep], vec![pv, pos_rep.neg()]]));
                    self.bve_eliminated[v] = true;
                    count += 1;
                }
            }
        }

        self.lrat_flush_deletes(&mut del_batch);
        self.scrub_deleted_watches();
        (true, count)
    }

    /// Level-0 pure-RUP certified Bounded Variable Elimination (BVE).
    ///
    /// Eliminates low-occurrence non-protected variables via pure resolution (each resolvent is
    /// logged with 2-hint pure RUP `[l0_hints..., cid_pos, cid_neg]`, zero RAT rules!) and
    /// deletes eliminated clauses via standard LRAT `d` steps. Preserves exact SAT models via
    /// `self.bve_stack`. Returns `false` if UNSAT is proved at level 0.
    pub fn bve_lrat(
        &mut self,
        protected_vars: &[bool],
        max_elims: usize,
        deadline: Option<std::time::Instant>,
    ) -> bool {
        debug_assert!(self.lrat.is_some());
        self.cancel_until(0);
        if !self.ok {
            return false;
        }
        if self.lrat.as_ref().is_some_and(|l| l.budget_exceeded) {
            return true;
        }
        self.lrat_materialize_all_l0_units();
        if self.bve_eliminated.len() < self.num_vars {
            self.bve_eliminated.resize(self.num_vars, false);
        }

        let mut occ: Vec<Vec<u32>> = vec![Vec::new(); self.num_vars * 2];
        for (cref, cl) in self.clauses.iter().enumerate() {
            if cl.deleted {
                continue;
            }
            let start = cl.start as usize;
            let end = start + cl.len as usize;
            for idx in start..end {
                occ[self.lit_pool[idx].0 as usize].push(cref as u32);
            }
        }

        let mut order: Vec<usize> = (0..self.num_vars)
            .filter(|&v| {
                !protected_vars.get(v).copied().unwrap_or(false)
                    && self.assigns[v] == 0
                    && !self.bve_eliminated[v]
            })
            .collect();
        order.sort_unstable_by_key(|&v| {
            let p = occ[Lit::pos(v).0 as usize].len();
            let n = occ[Lit::neg_var(v).0 as usize].len();
            p.saturating_mul(n).saturating_add(p + n)
        });

        let mut del_batch: Vec<u64> = Vec::with_capacity(64);
        let mut pos_irred: Vec<u32> = Vec::with_capacity(8);
        let mut neg_irred: Vec<u32> = Vec::with_capacity(8);
        let mut all_mentioning: Vec<u32> = Vec::with_capacity(16);
        let mut resolvents: Vec<(Vec<Lit>, u64, u64)> = Vec::with_capacity(16);
        let mut res_buf: Vec<Lit> = Vec::with_capacity(16);
        let mut hints: Vec<u64> = Vec::with_capacity(16);
        let mut elims = 0usize;

        for (step_i, &v) in order.iter().enumerate() {
            if elims >= max_elims {
                break;
            }
            if (step_i & 127) == 0 {
                if self.lrat.as_ref().is_some_and(|l| l.budget_exceeded) {
                    break;
                }
                if let Some(dl) = deadline {
                    if std::time::Instant::now() >= dl {
                        break;
                    }
                }
            }
            if self.assigns[v] != 0 || self.bve_eliminated[v] {
                continue;
            }

            let plit = Lit::pos(v);
            let nlit = Lit::neg_var(v);
            pos_irred.clear();
            neg_irred.clear();
            all_mentioning.clear();

            for &c in &occ[plit.0 as usize] {
                let cl = &self.clauses[c as usize];
                if cl.deleted {
                    continue;
                }
                all_mentioning.push(c);
                if !cl.learned {
                    pos_irred.push(c);
                }
            }
            for &c in &occ[nlit.0 as usize] {
                let cl = &self.clauses[c as usize];
                if cl.deleted {
                    continue;
                }
                all_mentioning.push(c);
                if !cl.learned {
                    neg_irred.push(c);
                }
            }

            let np = pos_irred.len();
            let nn = neg_irred.len();

            if np == 0 || nn == 0 {
                if !all_mentioning.is_empty() {
                    let mut saved = Vec::with_capacity(np + nn);
                    for &c in pos_irred.iter().chain(neg_irred.iter()) {
                        let cl = &self.clauses[c as usize];
                        let s = cl.start as usize;
                        saved.push(self.lit_pool[s..(s + cl.len as usize)].to_vec());
                    }
                    if !saved.is_empty() {
                        self.bve_stack.push((v, saved));
                    }
                    for &c in &all_mentioning {
                        self.delete_clause_lrat(c, &mut del_batch);
                    }
                }
                self.bve_eliminated[v] = true;
                elims += 1;
                if del_batch.len() >= 64 {
                    self.lrat_flush_deletes(&mut del_batch);
                }
                continue;
            }

            if np > 8 || nn > 8 {
                continue;
            }

            resolvents.clear();
            let max_allowed = np + nn;
            let mut abort = false;

            'outer: for &pc in &pos_irred {
                let p_cid = self.lrat.as_ref().unwrap().clause_ids[pc as usize];
                if p_cid == 0 {
                    abort = true;
                    break;
                }
                let ps = self.clauses[pc as usize].start as usize;
                let pe = ps + self.clauses[pc as usize].len as usize;
                for &nc in &neg_irred {
                    let n_cid = self.lrat.as_ref().unwrap().clause_ids[nc as usize];
                    if n_cid == 0 {
                        abort = true;
                        break 'outer;
                    }
                    let ns = self.clauses[nc as usize].start as usize;
                    let ne = ns + self.clauses[nc as usize].len as usize;

                    res_buf.clear();
                    let mut taut = false;
                    for idx in ps..pe {
                        let l = self.lit_pool[idx];
                        if l == plit {
                            continue;
                        }
                        let lv = self.lit_val(l);
                        if lv == 1 {
                            taut = true;
                            break;
                        }
                        if lv == 0 {
                            res_buf.push(l);
                        }
                    }
                    if taut {
                        continue;
                    }
                    for idx in ns..ne {
                        let l = self.lit_pool[idx];
                        if l == nlit {
                            continue;
                        }
                        let lv = self.lit_val(l);
                        if lv == 1 {
                            taut = true;
                            break;
                        }
                        if lv == 0 {
                            if res_buf.contains(&l.neg()) {
                                taut = true;
                                break;
                            }
                            if !res_buf.contains(&l) {
                                res_buf.push(l);
                            }
                        }
                    }
                    if taut {
                        continue;
                    }
                    if res_buf.len() > 10 {
                        abort = true;
                        break 'outer;
                    }
                    resolvents.push((res_buf.clone(), p_cid, n_cid));
                    if resolvents.len() > max_allowed {
                        abort = true;
                        break 'outer;
                    }
                }
            }

            if abort {
                continue;
            }

            let mut saved = Vec::with_capacity(np + nn);
            for &c in pos_irred.iter().chain(neg_irred.iter()) {
                let cl = &self.clauses[c as usize];
                let s = cl.start as usize;
                saved.push(self.lit_pool[s..(s + cl.len as usize)].to_vec());
            }
            self.bve_stack.push((v, saved));

            for ri in 0..resolvents.len() {
                let (ref rlits, p_cid, n_cid) = resolvents[ri];
                res_buf.clear();
                hints.clear();
                let mut sat_l0 = false;
                let stamp = self.lrat.as_mut().unwrap().next_l0_stamp();

                for &pc in pos_irred.iter().chain(neg_irred.iter()) {
                    let cid_c = self.lrat.as_ref().unwrap().clause_ids[pc as usize];
                    if cid_c != p_cid && cid_c != n_cid {
                        continue;
                    }
                    let cs = self.clauses[pc as usize].start as usize;
                    let ce = cs + self.clauses[pc as usize].len as usize;
                    for idx in cs..ce {
                        let l = self.lit_pool[idx];
                        if l.var() != v && self.lit_val(l) == -1 {
                            let lv = l.var();
                            let lrat = self.lrat.as_mut().unwrap();
                            if lrat.l0_seen[lv] != stamp {
                                lrat.l0_seen[lv] = stamp;
                                hints.push(lrat.unit_id[lv]);
                            }
                        }
                    }
                }
                for &l in rlits {
                    match self.lit_val(l) {
                        1 => {
                            sat_l0 = true;
                            break;
                        }
                        -1 => {
                            let lv = l.var();
                            let lrat = self.lrat.as_mut().unwrap();
                            if lrat.l0_seen[lv] != stamp {
                                lrat.l0_seen[lv] = stamp;
                                hints.push(lrat.unit_id[lv]);
                            }
                        }
                        _ => res_buf.push(l),
                    }
                }
                if sat_l0 {
                    continue;
                }
                hints.push(p_cid);
                hints.push(n_cid);
                match self.lrat_add_derived(&res_buf, &hints, false, 0) {
                    Err(()) => return false,
                    Ok(Some(new_cref)) => {
                        for &nl in &res_buf {
                            occ[nl.0 as usize].push(new_cref);
                        }
                    }
                    Ok(None) => {
                        if self.assigns[v] != 0 {
                            break;
                        }
                    }
                }
            }

            if self.assigns[v] == 0 {
                for &c in &all_mentioning {
                    self.delete_clause_lrat(c, &mut del_batch);
                }
                self.bve_eliminated[v] = true;
                elims += 1;
                if del_batch.len() >= 64 {
                    self.lrat_flush_deletes(&mut del_batch);
                }
            }
        }

        self.lrat_flush_deletes(&mut del_batch);
        self.scrub_deleted_watches();
        true
    }

    fn lrat_vivify_analyze(
        &mut self,
        start_cref: u32,
        exclude_var: Option<usize>,
        out_decisions: &mut Vec<Lit>,
        out_hints: &mut Vec<u64>,
    ) {
        let stamp = self.next_seen_stamp();
        self.analyze_stack.clear();
        out_decisions.clear();
        out_hints.clear();
        self.lrat.as_mut().unwrap().res_vars.clear();

        if let Some(ev) = exclude_var {
            self.seen[ev] = stamp;
        }

        let s_start = self.clauses[start_cref as usize].start as usize;
        let s_end = s_start + self.clauses[start_cref as usize].len as usize;
        let mut l0_vars_local = Vec::new();

        for idx in s_start..s_end {
            let q = self.lit_pool[idx];
            let qv = q.var();
            if self.seen[qv] == stamp {
                continue;
            }
            if self.level[qv] == 0 {
                l0_vars_local.push(qv);
            } else {
                self.seen[qv] = stamp;
                if self.reason[qv] == REASON_DECISION {
                    let dec_lit = self.trail[self.lrat.as_ref().unwrap().trail_pos[qv] as usize];
                    out_decisions.push(dec_lit);
                } else {
                    self.analyze_stack.push(qv);
                    self.lrat.as_mut().unwrap().res_vars.push(qv);
                }
            }
        }

        while let Some(v) = self.analyze_stack.pop() {
            let r = self.reason[v];
            debug_assert!(r != REASON_DECISION && (r & REASON_BINARY_BIT) == 0);
            let rs = self.clauses[r as usize].start as usize;
            let re = rs + self.clauses[r as usize].len as usize;
            for idx in rs..re {
                let qv = self.lit_pool[idx].var();
                if self.seen[qv] == stamp {
                    continue;
                }
                if self.level[qv] == 0 {
                    l0_vars_local.push(qv);
                } else {
                    self.seen[qv] = stamp;
                    if self.reason[qv] == REASON_DECISION {
                        let dec_lit = self.trail[self.lrat.as_ref().unwrap().trail_pos[qv] as usize];
                        out_decisions.push(dec_lit);
                    } else {
                        self.analyze_stack.push(qv);
                        self.lrat.as_mut().unwrap().res_vars.push(qv);
                    }
                }
            }
        }

        let lrat = self.lrat.as_mut().unwrap();
        let trail_pos = &lrat.trail_pos;
        lrat.res_vars.sort_unstable_by_key(|&v| trail_pos[v]);
        let l0_stamp = lrat.next_l0_stamp();
        for &lv in &l0_vars_local {
            if lrat.l0_seen[lv] != l0_stamp {
                lrat.l0_seen[lv] = l0_stamp;
                let uid = lrat.unit_id[lv];
                debug_assert!(uid != 0, "vivify level-0 var {lv} missing unit_id");
                out_hints.push(uid);
            }
        }
        for &rv in &lrat.res_vars {
            let r = self.reason[rv];
            out_hints.push(lrat.clause_ids[r as usize]);
        }
        out_hints.push(lrat.clause_ids[start_cref as usize]);
    }

    /// Pure-RUP certified clause vivification (preprocessing & periodic inprocessing).
    /// Strengthens clauses via temporary decision-chain BCP (`propagate_ignoring`), emitting
    /// exact pure-RUP LRAT steps (`+0` new checker rules). Returns `false` on level-0 UNSAT.
    pub fn vivify_lrat(
        &mut self,
        max_clauses: usize,
        include_irred: bool,
        deadline: Option<std::time::Instant>,
    ) -> bool {
        debug_assert!(self.lrat.is_some());
        self.cancel_until(0);
        if !self.ok {
            return false;
        }
        if self.lrat.as_ref().is_some_and(|l| l.budget_exceeded) {
            return true;
        }
        self.lrat_materialize_all_l0_units();

        let mut cands: Vec<u32> = Vec::new();
        for (idx, cl) in self.clauses.iter().enumerate() {
            if cl.deleted || cl.len < 3 || cl.len > 24 {
                continue;
            }
            if cl.learned {
                if cl.lbd <= 8 {
                    cands.push(idx as u32);
                }
            } else if include_irred && cl.len >= 3 {
                cands.push(idx as u32);
            }
        }
        cands.sort_unstable_by(|&a, &b| {
            let ca = &self.clauses[a as usize];
            let cb = &self.clauses[b as usize];
            ca.learned
                .cmp(&cb.learned)
                .reverse()
                .then_with(|| ca.lbd.cmp(&cb.lbd))
                .then_with(|| ca.len.cmp(&cb.len))
        });
        if cands.len() > max_clauses {
            cands.truncate(max_clauses);
        }

        let mut del_batch: Vec<u64> = Vec::with_capacity(64);
        let mut work: Vec<Lit> = Vec::with_capacity(24);
        let mut l0_dropped: Vec<usize> = Vec::with_capacity(8);
        let mut used_decs: Vec<Lit> = Vec::with_capacity(24);
        let mut hints: Vec<u64> = Vec::with_capacity(64);
        let mut new_clause: Vec<Lit> = Vec::with_capacity(24);

        for (ci, &cref) in cands.iter().enumerate() {
            if (ci & 31) == 0 {
                if self.lrat.as_ref().is_some_and(|l| l.budget_exceeded)
                    || self
                        .stop_flag
                        .as_ref()
                        .is_some_and(|f| f.load(Ordering::Relaxed))
                {
                    break;
                }
                if let Some(dl) = deadline {
                    if std::time::Instant::now() >= dl {
                        break;
                    }
                }
            }
            let cidx = cref as usize;
            if self.clauses[cidx].deleted {
                continue;
            }
            let old_cid = self.lrat.as_ref().unwrap().clause_ids[cidx];
            if old_cid == 0 {
                continue;
            }
            let learned = self.clauses[cidx].learned;
            let lbd = self.clauses[cidx].lbd;
            let start = self.clauses[cidx].start as usize;
            let end = start + self.clauses[cidx].len as usize;

            work.clear();
            l0_dropped.clear();
            let mut sat_l0 = false;
            for idx in start..end {
                let l = self.lit_pool[idx];
                match self.lit_val(l) {
                    1 => {
                        sat_l0 = true;
                        break;
                    }
                    -1 => l0_dropped.push(l.var()),
                    _ => work.push(l),
                }
            }
            if sat_l0 {
                self.delete_clause_lrat(cref, &mut del_batch);
                continue;
            }
            if work.len() < 2 {
                hints.clear();
                let stamp = self.lrat.as_mut().unwrap().next_l0_stamp();
                for &lv in &l0_dropped {
                    let lrat = self.lrat.as_mut().unwrap();
                    if lrat.l0_seen[lv] != stamp {
                        lrat.l0_seen[lv] = stamp;
                        hints.push(lrat.unit_id[lv]);
                    }
                }
                hints.push(old_cid);
                let add_res = self.lrat_add_derived(&work, &hints, learned, lbd);
                self.delete_clause_lrat(cref, &mut del_batch);
                if add_res.is_err() {
                    return false;
                }
                continue;
            }

            let act = &self.activity;
            work.sort_unstable_by(|a, b| act[b.var()].total_cmp(&act[a.var()]));

            let mut modified = false;
            for i in 0..work.len() {
                let lit = work[i];
                let lv = self.lit_val(lit);
                if lv == 1 {
                    if i + 1 < work.len()
                        && self.level[lit.var()] >= 1
                        && self.reason[lit.var()] != REASON_DECISION
                    {
                        let r_lit = self.reason[lit.var()];
                        self.lrat_vivify_analyze(
                            r_lit,
                            Some(lit.var()),
                            &mut used_decs,
                            &mut hints,
                        );
                        new_clause.clear();
                        new_clause.push(lit);
                        for &d in &used_decs {
                            let nd = d.neg();
                            if !new_clause.contains(&nd) {
                                new_clause.push(nd);
                            }
                        }
                        self.cancel_until(0);
                        let new_lbd = lbd.min(new_clause.len() as u32);
                        let add_res = self.lrat_add_derived(&new_clause, &hints, learned, new_lbd);
                        self.delete_clause_lrat(cref, &mut del_batch);
                        if add_res.is_err() {
                            return false;
                        }
                        modified = true;
                    }
                    break;
                } else if lv == -1 {
                    // Check tail literals `work[i+1..]`:
                    // - If any tail literal `wl` is already implied TRUE (`lit_val == 1`) at level >= 1,
                    //   Case 1 on `wl` yields a strictly shorter subclause with zero `old_cid` needed
                    //   (and avoids `C0` conflicting early under `!wl`!).
                    // - If any tail literal is assigned FALSE (`lit_val == -1`), its negation is already
                    //   true on the trail, which would make its reason hint already satisfied under `new_clause`.
                    let mut tail_true_lit: Option<Lit> = None;
                    let mut any_tail_assigned = false;
                    for &wl in &work[i + 1..] {
                        let wv = self.lit_val(wl);
                        if wv != 0 {
                            any_tail_assigned = true;
                            if wv == 1
                                && tail_true_lit.is_none()
                                && self.level[wl.var()] >= 1
                                && self.reason[wl.var()] != REASON_DECISION
                            {
                                tail_true_lit = Some(wl);
                            }
                        }
                    }
                    if let Some(wl) = tail_true_lit {
                        let r_wl = self.reason[wl.var()];
                        self.lrat_vivify_analyze(
                            r_wl,
                            Some(wl.var()),
                            &mut used_decs,
                            &mut hints,
                        );
                        new_clause.clear();
                        new_clause.push(wl);
                        for &d in &used_decs {
                            let nd = d.neg();
                            if !new_clause.contains(&nd) {
                                new_clause.push(nd);
                            }
                        }
                        self.cancel_until(0);
                        let new_lbd = lbd.min(new_clause.len() as u32);
                        let add_res = self.lrat_add_derived(&new_clause, &hints, learned, new_lbd);
                        self.delete_clause_lrat(cref, &mut del_batch);
                        if add_res.is_err() {
                            return false;
                        }
                        modified = true;
                    } else if !any_tail_assigned
                        && self.level[lit.var()] >= 1
                        && self.reason[lit.var()] != REASON_DECISION
                    {
                        let r_lit = self.reason[lit.var()];
                        self.lrat_vivify_analyze(
                            r_lit,
                            Some(lit.var()),
                            &mut used_decs,
                            &mut hints,
                        );
                        // Under just the prefix decisions D, propagation proved !lit.
                        // Negating the strengthened clause also assigns the suffix,
                        // which could satisfy a hint or conflict early in that chain.
                        // First prove (!D | !lit), then resolve it with the original
                        // clause. Every decision in D falsifies a retained literal.
                        new_clause.clear();
                        new_clause.extend(used_decs.iter().map(|d| d.neg()));
                        new_clause.push(lit.neg());
                        let lrat = self.lrat.as_mut().unwrap();
                        let lemma = lrat.log_add(&new_clause, &hints);
                        hints.clear();
                        hints.extend(l0_dropped.iter().map(|&v| lrat.unit_id[v]));
                        hints.push(lemma);
                        hints.push(old_cid);
                        new_clause.clear();
                        for (j, &wl) in work.iter().enumerate() {
                            if j != i {
                                new_clause.push(wl);
                            }
                        }
                        self.cancel_until(0);
                        let new_lbd = lbd.min(new_clause.len() as u32);
                        let add_res = self.lrat_add_derived(&new_clause, &hints, learned, new_lbd);
                        self.delete_clause_lrat(cref, &mut del_batch);
                        if add_res.is_err() {
                            return false;
                        }
                        modified = true;
                    }
                    break;
                } else {
                    self.new_decision_level();
                    self.enqueue(lit.neg(), REASON_DECISION);
                    if let Some(Conflict::Clause(ccref)) = self.propagate_ignoring(cref) {
                        self.lrat_vivify_analyze(
                            ccref,
                            None,
                            &mut used_decs,
                            &mut hints,
                        );
                        new_clause.clear();
                        for &d in &used_decs {
                            let nd = d.neg();
                            if !new_clause.contains(&nd) {
                                new_clause.push(nd);
                            }
                        }
                        self.cancel_until(0);
                        if new_clause.len() < work.len() || !l0_dropped.is_empty() {
                            let new_lbd = lbd.min(new_clause.len() as u32);
                            let add_res =
                                self.lrat_add_derived(&new_clause, &hints, learned, new_lbd);
                            self.delete_clause_lrat(cref, &mut del_batch);
                            if add_res.is_err() {
                                return false;
                            }
                        }
                        modified = true;
                        break;
                    }
                }
            }
            if !modified {
                self.cancel_until(0);
                if !l0_dropped.is_empty() {
                    hints.clear();
                    let stamp = self.lrat.as_mut().unwrap().next_l0_stamp();
                    for &lv in &l0_dropped {
                        let lrat = self.lrat.as_mut().unwrap();
                        if lrat.l0_seen[lv] != stamp {
                            lrat.l0_seen[lv] = stamp;
                            hints.push(lrat.unit_id[lv]);
                        }
                    }
                    hints.push(old_cid);
                    let new_lbd = lbd.min(work.len() as u32);
                    let add_res = self.lrat_add_derived(&work, &hints, learned, new_lbd);
                    self.delete_clause_lrat(cref, &mut del_batch);
                    if add_res.is_err() {
                        return false;
                    }
                }
            }
            if del_batch.len() >= 64 {
                self.lrat_flush_deletes(&mut del_batch);
            }
        }

        self.lrat_flush_deletes(&mut del_batch);
        true
    }

    /// Delete clause `cref` in non-certified mode (`lrat.is_none()`).
    fn delete_clause_fast(&mut self, cref: u32) {
        let idx = cref as usize;
        if self.clauses[idx].deleted {
            return;
        }
        let is_learned = self.clauses[idx].learned;
        let len = self.clauses[idx].len as usize;
        let start = self.clauses[idx].start as usize;
        self.clauses[idx].deleted = true;
        if is_learned {
            self.num_learnts_active = self.num_learnts_active.saturating_sub(1);
        }
        if len == 2 {
            let a = self.lit_pool[start];
            let b = self.lit_pool[start + 1];
            let bin_wcref = cref | WATCH_BINARY_BIT;
            self.bin_watches[a.0 as usize].retain(|w| w.cref != bin_wcref);
            self.bin_watches[b.0 as usize].retain(|w| w.cref != bin_wcref);
        }
    }

    /// Attach a derived clause at level 0 in non-certified mode (`lrat.is_none() && proof.is_none()`).
    /// Returns `Ok(Some(cref))` for len >= 3, `Ok(None)` for unit or inline binary, `Err(())` on UNSAT.
    fn add_derived_fast(&mut self, lits: &[Lit], learned: bool, lbd: u32) -> Result<Option<u32>, ()> {
        debug_assert_eq!(self.decision_level(), 0);
        match lits.len() {
            0 => {
                self.ok = false;
                Err(())
            }
            1 => {
                let u = lits[0];
                match self.lit_val(u) {
                    -1 => {
                        self.ok = false;
                        Err(())
                    }
                    1 => Ok(None),
                    _ => {
                        self.enqueue(u, REASON_DECISION);
                        if self.propagate().is_some() {
                            self.ok = false;
                            return Err(());
                        }
                        Ok(None)
                    }
                }
            }
            2 => {
                let a = lits[0];
                let b = lits[1];
                if !self.bin_watches[a.0 as usize].iter().any(|w| w.blocker == b) {
                    self.bin_watches[a.0 as usize].push(Watch {
                        blocker: b,
                        cref: BINARY_CREF,
                    });
                    self.bin_watches[b.0 as usize].push(Watch {
                        blocker: a,
                        cref: BINARY_CREF,
                    });
                }
                Ok(None)
            }
            _ => {
                let eff_lbd = if learned { lbd.min(lits.len() as u32) } else { lbd };
                Ok(Some(self.attach_clause(lits, learned, eff_lbd)))
            }
        }
    }

    /// Equivalence-preserving level-0 subsumption and self-subsuming resolution (SSR)
    /// for non-certified mode (`lrat.is_none() && proof.is_none()`).
    pub fn subsume_and_strengthen_fast(
        &mut self,
        max_checks: usize,
        deadline: Option<std::time::Instant>,
    ) -> bool {
        debug_assert!(self.lrat.is_none() && self.proof.is_none());
        self.cancel_until(0);
        if !self.ok {
            return false;
        }

        let mut clean_buf: Vec<Lit> = Vec::with_capacity(16);
        let init_len = self.clauses.len();
        for cref in 0..init_len {
            if self.clauses[cref].deleted {
                continue;
            }
            let start = self.clauses[cref].start as usize;
            let end = start + self.clauses[cref].len as usize;
            let learned = self.clauses[cref].learned;
            let lbd = self.clauses[cref].lbd;
            let mut sat_l0 = false;
            let mut has_false_l0 = false;
            for idx in start..end {
                let v = self.lit_val(self.lit_pool[idx]);
                if v == 1 {
                    sat_l0 = true;
                    break;
                }
                if v == -1 {
                    has_false_l0 = true;
                }
            }
            if sat_l0 {
                self.delete_clause_fast(cref as u32);
                continue;
            }
            if has_false_l0 {
                clean_buf.clear();
                for idx in start..end {
                    let lit = self.lit_pool[idx];
                    if self.lit_val(lit) != -1 {
                        clean_buf.push(lit);
                    }
                }
                self.delete_clause_fast(cref as u32);
                if self.add_derived_fast(&clean_buf, learned, lbd).is_err() {
                    return false;
                }
            }
        }

        let n_clauses = self.clauses.len();
        let mut occ: Vec<Vec<u32>> = vec![Vec::new(); self.num_vars * 2];
        let mut sigs: Vec<u64> = vec![0; n_clauses];
        let mut short_cands: Vec<u32> = Vec::new();
        for cref in 0..n_clauses {
            let cl = &self.clauses[cref];
            if cl.deleted || cl.len < 2 || cl.len > 16 {
                continue;
            }
            let start = cl.start as usize;
            let end = start + cl.len as usize;
            sigs[cref] = Self::clause_sig(&self.lit_pool[start..end]);
            for idx in start..end {
                occ[self.lit_pool[idx].0 as usize].push(cref as u32);
            }
            if cl.len <= 8 {
                short_cands.push(cref as u32);
            }
        }
        short_cands.sort_unstable_by_key(|&c| self.clauses[c as usize].len);

        let mut checks = 0usize;
        let mut a_lits: Vec<Lit> = Vec::with_capacity(8);
        let mut new_b_lits: Vec<Lit> = Vec::with_capacity(16);

        for &a_cref in &short_cands {
            if checks >= max_checks {
                break;
            }
            if (checks & 255) == 0 {
                if self
                    .stop_flag
                    .as_ref()
                    .is_some_and(|f| f.load(Ordering::Relaxed))
                {
                    break;
                }
                if let Some(dl) = deadline {
                    if std::time::Instant::now() >= dl {
                        break;
                    }
                }
            }
            let a_idx = a_cref as usize;
            if self.clauses[a_idx].deleted {
                continue;
            }
            let a_start = self.clauses[a_idx].start as usize;
            let a_len = self.clauses[a_idx].len as usize;
            a_lits.clear();
            let mut a_valid = true;
            for idx in a_start..(a_start + a_len) {
                let l = self.lit_pool[idx];
                if self.lit_val(l) != 0 {
                    a_valid = false;
                    break;
                }
                a_lits.push(l);
            }
            if !a_valid {
                continue;
            }
            let a_sig = sigs[a_idx];

            // Forward subsumption
            let min_lit = *a_lits
                .iter()
                .min_by_key(|&&l| occ[l.0 as usize].len())
                .unwrap();
            let cand_list_len = occ[min_lit.0 as usize].len().min(64);
            for k in 0..cand_list_len {
                let b_cref = occ[min_lit.0 as usize][k];
                if b_cref == a_cref {
                    continue;
                }
                let b_idx = b_cref as usize;
                if self.clauses[b_idx].deleted || (self.clauses[b_idx].len as usize) < a_len {
                    continue;
                }
                if (a_sig & !sigs[b_idx]) != 0 {
                    continue;
                }
                checks += 1;
                let b_start = self.clauses[b_idx].start as usize;
                let b_end = b_start + self.clauses[b_idx].len as usize;
                let b_slice = &self.lit_pool[b_start..b_end];
                if a_lits.iter().all(|l| b_slice.contains(l)) {
                    if !self.clauses[b_idx].learned && self.clauses[a_idx].learned {
                        self.clauses[a_idx].learned = false;
                        self.num_learnts_active = self.num_learnts_active.saturating_sub(1);
                    }
                    self.delete_clause_fast(b_cref);
                }
            }

            // Self-subsuming resolution (SSR)
            if a_len <= 4 {
                for pi in 0..a_lits.len() {
                    let p = a_lits[pi];
                    let neg_p = p.neg();
                    let neg_list_len = occ[neg_p.0 as usize].len().min(64);
                    let mut r_sig = 0u64;
                    for (qi, &q) in a_lits.iter().enumerate() {
                        if qi != pi {
                            r_sig |= 1u64 << (q.var() & 63);
                        }
                    }
                    for k in 0..neg_list_len {
                        let b_cref = occ[neg_p.0 as usize][k];
                        let b_idx = b_cref as usize;
                        if b_cref == a_cref
                            || self.clauses[b_idx].deleted
                            || (self.clauses[b_idx].len as usize) < a_len
                        {
                            continue;
                        }
                        if (r_sig & !sigs[b_idx]) != 0 {
                            continue;
                        }
                        checks += 1;
                        let b_start = self.clauses[b_idx].start as usize;
                        let b_end = b_start + self.clauses[b_idx].len as usize;
                        let b_slice = &self.lit_pool[b_start..b_end];
                        let mut matches = true;
                        for (qi, &q) in a_lits.iter().enumerate() {
                            if qi != pi && !b_slice.contains(&q) {
                                matches = false;
                                break;
                            }
                        }
                        if !matches {
                            continue;
                        }
                        let b_learned = self.clauses[b_idx].learned;
                        let b_lbd = self.clauses[b_idx].lbd;
                        new_b_lits.clear();
                        let mut sat_l0 = false;
                        for idx in b_start..b_end {
                            let bl = self.lit_pool[idx];
                            if bl == neg_p {
                                continue;
                            }
                            let lv = self.lit_val(bl);
                            if lv == 1 {
                                sat_l0 = true;
                                break;
                            }
                            if lv == 0 {
                                new_b_lits.push(bl);
                            }
                        }
                        if sat_l0 {
                            self.delete_clause_fast(b_cref);
                            continue;
                        }
                        self.delete_clause_fast(b_cref);
                        match self.add_derived_fast(&new_b_lits, b_learned, b_lbd) {
                            Err(()) => return false,
                            Ok(Some(new_cref)) => {
                                let nsig = Self::clause_sig(&new_b_lits);
                                if sigs.len() <= new_cref as usize {
                                    sigs.resize(new_cref as usize + 1, 0);
                                }
                                sigs[new_cref as usize] = nsig;
                                for &nl in &new_b_lits {
                                    occ[nl.0 as usize].push(new_cref);
                                }
                            }
                            Ok(None) => {}
                        }
                    }
                    if self.clauses[a_idx].deleted {
                        break;
                    }
                }
            }
        }

        self.scrub_deleted_watches();
        true
    }

    /// Collect the subset of active decision literals (level >= 1) responsible for either
    /// a propagation conflict or a non-decision propagated variable `prop_var`.
    fn vivify_collect_decisions(
        &mut self,
        seed: Result<Conflict, usize>,
        out_decs: &mut Vec<Lit>,
    ) {
        out_decs.clear();
        self.analyze_stack.clear();
        let stamp = self.next_seen_stamp();

        let push_var = |v: usize, seen: &mut [u32], level: &[u32], stack: &mut Vec<usize>| {
            if level[v] >= 1 && seen[v] != stamp {
                seen[v] = stamp;
                stack.push(v);
            }
        };

        match seed {
            Ok(Conflict::Binary(a, b)) => {
                push_var(a.var(), &mut self.seen, &self.level, &mut self.analyze_stack);
                push_var(b.var(), &mut self.seen, &self.level, &mut self.analyze_stack);
            }
            Ok(Conflict::Clause(ccref)) => {
                let s = self.clauses[ccref as usize].start as usize;
                let e = s + self.clauses[ccref as usize].len as usize;
                for idx in s..e {
                    push_var(
                        self.lit_pool[idx].var(),
                        &mut self.seen,
                        &self.level,
                        &mut self.analyze_stack,
                    );
                }
            }
            Err(prop_var) => {
                self.seen[prop_var] = stamp;
                let r = self.reason[prop_var];
                debug_assert_ne!(r, REASON_DECISION);
                if (r & REASON_BINARY_BIT) != 0 {
                    let q = Lit(r & !REASON_BINARY_BIT);
                    push_var(q.var(), &mut self.seen, &self.level, &mut self.analyze_stack);
                } else {
                    let s = self.clauses[r as usize].start as usize;
                    let e = s + self.clauses[r as usize].len as usize;
                    for idx in s..e {
                        push_var(
                            self.lit_pool[idx].var(),
                            &mut self.seen,
                            &self.level,
                            &mut self.analyze_stack,
                        );
                    }
                }
            }
        }

        while let Some(v) = self.analyze_stack.pop() {
            let r = self.reason[v];
            if r == REASON_DECISION {
                let dec = if self.assigns[v] > 0 {
                    Lit::pos(v)
                } else {
                    Lit::neg_var(v)
                };
                out_decs.push(dec);
            } else if (r & REASON_BINARY_BIT) != 0 {
                let q = Lit(r & !REASON_BINARY_BIT);
                push_var(q.var(), &mut self.seen, &self.level, &mut self.analyze_stack);
            } else {
                let s = self.clauses[r as usize].start as usize;
                let e = s + self.clauses[r as usize].len as usize;
                for idx in s..e {
                    push_var(
                        self.lit_pool[idx].var(),
                        &mut self.seen,
                        &self.level,
                        &mut self.analyze_stack,
                    );
                }
            }
        }
    }

    /// Fast equivalence-preserving clause vivification for non-certified CDCL mode
    /// (`lrat.is_none() && proof.is_none()`). Returns `false` if level-0 UNSAT is proved.
    pub fn vivify_fast(
        &mut self,
        max_clauses: usize,
        include_irred: bool,
        deadline: Option<std::time::Instant>,
    ) -> bool {
        debug_assert!(self.lrat.is_none() && self.proof.is_none());
        self.cancel_until(0);
        if !self.ok {
            return false;
        }

        let mut cands: Vec<u32> = Vec::new();
        for (idx, cl) in self.clauses.iter().enumerate() {
            if cl.deleted || cl.len < 3 || cl.len > 24 {
                continue;
            }
            if cl.learned {
                if cl.lbd <= 8 {
                    cands.push(idx as u32);
                }
            } else if include_irred {
                cands.push(idx as u32);
            }
        }
        cands.sort_unstable_by(|&a, &b| {
            let ca = &self.clauses[a as usize];
            let cb = &self.clauses[b as usize];
            ca.learned
                .cmp(&cb.learned)
                .reverse()
                .then_with(|| ca.lbd.cmp(&cb.lbd))
                .then_with(|| ca.len.cmp(&cb.len))
        });
        if cands.len() > max_clauses {
            cands.truncate(max_clauses);
        }

        let mut work: Vec<Lit> = Vec::with_capacity(24);
        let mut used_decs: Vec<Lit> = Vec::with_capacity(24);
        let mut new_clause: Vec<Lit> = Vec::with_capacity(24);

        for (ci, &cref) in cands.iter().enumerate() {
            if (ci & 31) == 0 {
                if self
                    .stop_flag
                    .as_ref()
                    .is_some_and(|f| f.load(Ordering::Relaxed))
                {
                    break;
                }
                if let Some(dl) = deadline {
                    if std::time::Instant::now() >= dl {
                        break;
                    }
                }
            }
            let cidx = cref as usize;
            if self.clauses[cidx].deleted {
                continue;
            }
            let learned = self.clauses[cidx].learned;
            let lbd = self.clauses[cidx].lbd;
            let start = self.clauses[cidx].start as usize;
            let end = start + self.clauses[cidx].len as usize;

            work.clear();
            let mut sat_l0 = false;
            let mut had_l0_false = false;
            for idx in start..end {
                let l = self.lit_pool[idx];
                match self.lit_val(l) {
                    1 => {
                        sat_l0 = true;
                        break;
                    }
                    -1 => had_l0_false = true,
                    _ => work.push(l),
                }
            }
            if sat_l0 {
                self.delete_clause_fast(cref);
                continue;
            }
            if work.len() < 2 {
                self.delete_clause_fast(cref);
                if self.add_derived_fast(&work, learned, lbd).is_err() {
                    return false;
                }
                continue;
            }

            let act = &self.activity;
            work.sort_unstable_by(|a, b| act[b.var()].total_cmp(&act[a.var()]));

            let mut modified = false;
            for i in 0..work.len() {
                let lit = work[i];
                let lv = self.lit_val(lit);
                if lv == 1 {
                    if i + 1 < work.len()
                        && self.level[lit.var()] >= 1
                        && self.reason[lit.var()] != REASON_DECISION
                    {
                        self.vivify_collect_decisions(Err(lit.var()), &mut used_decs);
                        new_clause.clear();
                        new_clause.push(lit);
                        for &d in &used_decs {
                            let nd = d.neg();
                            if !new_clause.contains(&nd) {
                                new_clause.push(nd);
                            }
                        }
                        self.cancel_until(0);
                        let new_lbd = lbd.min(new_clause.len() as u32);
                        self.delete_clause_fast(cref);
                        if self.add_derived_fast(&new_clause, learned, new_lbd).is_err() {
                            return false;
                        }
                        modified = true;
                    }
                    break;
                } else if lv == -1 {
                    if self.level[lit.var()] >= 1 && self.reason[lit.var()] != REASON_DECISION {
                        new_clause.clear();
                        for (j, &wl) in work.iter().enumerate() {
                            if j != i {
                                new_clause.push(wl);
                            }
                        }
                        self.cancel_until(0);
                        let new_lbd = lbd.min(new_clause.len() as u32);
                        self.delete_clause_fast(cref);
                        if self.add_derived_fast(&new_clause, learned, new_lbd).is_err() {
                            return false;
                        }
                        modified = true;
                    }
                    break;
                } else {
                    self.new_decision_level();
                    self.enqueue(lit.neg(), REASON_DECISION);
                    if let Some(conf) = self.propagate_ignoring(cref) {
                        self.vivify_collect_decisions(Ok(conf), &mut used_decs);
                        new_clause.clear();
                        for &d in &used_decs {
                            let nd = d.neg();
                            if !new_clause.contains(&nd) {
                                new_clause.push(nd);
                            }
                        }
                        self.cancel_until(0);
                        if new_clause.len() < work.len() || had_l0_false {
                            let new_lbd = lbd.min(new_clause.len() as u32);
                            self.delete_clause_fast(cref);
                            if self.add_derived_fast(&new_clause, learned, new_lbd).is_err() {
                                return false;
                            }
                        }
                        modified = true;
                        break;
                    }
                }
            }
            if !modified {
                self.cancel_until(0);
                if had_l0_false {
                    let new_lbd = lbd.min(work.len() as u32);
                    self.delete_clause_fast(cref);
                    if self.add_derived_fast(&work, learned, new_lbd).is_err() {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn pick_branch_lit(&mut self) -> Option<Lit> {
        while let Some(v) = self.heap.pop(&self.activity) {
            if self.assigns[v] == 0 && !self.is_eliminated(v) {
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
            .filter(|&v| self.assigns[v] == 0 && !self.is_eliminated(v))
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
            if v < self.num_vars && self.assigns[v] == 0 && !self.is_eliminated(v) {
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
        self.solve_with_core(assumptions, max_conflicts, deadline, None)
    }

    /// Trace the implication graph *before* backtracking. At the first
    /// failed assumption all decisions are assumptions. Empty levels from
    /// already-true literals do not contribute a decision.
    #[cold]
    fn failed_assumptions(&mut self, failed: Lit, core: &mut Vec<usize>) {
        core.push(self.decision_level() as usize);
        let stamp = self.next_seen_stamp();
        let mut stack = vec![failed.var()];
        while let Some(v) = stack.pop() {
            if self.level[v] == 0 || self.seen[v] == stamp {
                continue;
            }
            self.seen[v] = stamp;
            let reason = self.reason[v];
            if reason == REASON_DECISION {
                core.push(self.level[v] as usize - 1);
            } else if reason & REASON_BINARY_BIT != 0 {
                stack.push(Lit(reason & !REASON_BINARY_BIT).var());
            } else {
                let clause = &self.clauses[reason as usize];
                let start = clause.start as usize;
                let lits = &self.lit_pool[start..start + clause.len as usize];
                stack.extend(lits.iter().map(|l| l.var()));
            }
        }
        core.sort_unstable();
    }

    pub(crate) fn solve_with_core(
        &mut self,
        assumptions: &[Lit],
        max_conflicts: Option<u64>,
        deadline: Option<std::time::Instant>,
        mut core: Option<&mut Vec<usize>>,
    ) -> SolveStatus {
        if let Some(out) = &mut core {
            out.clear();
        }
        self.cancel_until(0);
        if !self.ok {
            return SolveStatus::Unsat;
        }
        if self
            .stop_flag
            .as_ref()
            .is_some_and(|f| f.load(Ordering::Relaxed))
        {
            return SolveStatus::Unknown;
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
        let mut focused_mode = !self.stable_only;
        let mut mode_switch_at = start_conflicts + 2_000;
        let mut mode_span = 2_000u64;
        let mut next_rephase = start_conflicts + 2_500;
        let mut rephase_span = 2_500u64;
        let mut next_probe = start_conflicts + 4_000;
        let mut next_vivify = start_conflicts + self.vivify_interval_init;
        let mut vivify_span = self.vivify_interval_span;
        let vivify_max = self.vivify_interval_max;
        let mut next_inproc = start_conflicts + self.inproc_interval_init;
        let mut inproc_span = self.inproc_interval_span;
        let restart_ema_mult = self.restart_ema_mult;
        let restart_min_conflicts = self.restart_min_conflicts;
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
                        self.bin_watches[a.0 as usize].push(Watch {
                            blocker: b,
                            cref: BINARY_CREF,
                        });
                        self.bin_watches[b.0 as usize].push(Watch {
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
                if (self.stats.conflicts & 63) == 0 {
                    if self
                        .stop_flag
                        .as_ref()
                        .is_some_and(|f| f.load(Ordering::Relaxed))
                    {
                        self.cancel_until(0);
                        return SolveStatus::Unknown;
                    }
                    if let Some(dl) = deadline {
                        if std::time::Instant::now() >= dl {
                            self.cancel_until(0);
                            return SolveStatus::Unknown;
                        }
                    }
                }
            } else {
                // Alternate between focused (agile Glucose EMA restarts) and stable (Luby + target phases).
                if !self.stable_only && self.stats.conflicts >= mode_switch_at {
                    focused_mode = !focused_mode;
                    mode_span = (mode_span.saturating_mul(3) / 2).min(40_000);
                    mode_switch_at = self.stats.conflicts + mode_span;
                    self.cancel_until(0);
                }

                let should_restart = if focused_mode {
                    conflicts_since_restart >= restart_min_conflicts
                        && self.lbd_fast_ema * restart_ema_mult > self.lbd_slow_ema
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
                    if self
                        .stop_flag
                        .as_ref()
                        .is_some_and(|f| f.load(Ordering::Relaxed))
                    {
                        return SolveStatus::Unknown;
                    }

                    // Periodic target-phase rephasing at level 0.
                    if self.stats.conflicts >= next_rephase {
                        self.rephase();
                        rephase_span = (rephase_span + 1_000).min(16_000);
                        next_rephase = self.stats.conflicts + rephase_span;
                    }

                    // Periodic pure-RUP certified inprocessing at level 0:
                    // ELS (binary equivalence substitution) -> conditional Subsumption/SSR -> Vivification.
                    if self.lrat.is_some()
                        && assumptions.is_empty()
                        && !self.lrat.as_ref().unwrap().budget_exceeded
                    {
                        if self.stats.conflicts >= next_inproc {
                            next_inproc = self.stats.conflicts + inproc_span;
                            inproc_span = (inproc_span.saturating_mul(3) / 2).min(12_000);
                            let prot = std::mem::take(&mut self.protected_vars);
                            let (ok_els, els_cnt) = self.els_lrat(&prot, deadline);
                            self.protected_vars = prot;
                            if !ok_els {
                                return SolveStatus::Unsat;
                            }
                            if els_cnt > 0 && !self.subsume_and_strengthen_lrat(20_000, deadline) {
                                return SolveStatus::Unsat;
                            }
                            if !self.vivify_lrat(200, false, deadline) {
                                return SolveStatus::Unsat;
                            }
                            next_vivify = self.stats.conflicts + vivify_span;
                        } else if self.stats.conflicts >= next_vivify {
                            next_vivify = self.stats.conflicts + vivify_span;
                            vivify_span = (vivify_span.saturating_mul(3) / 2).min(vivify_max);
                            if !self.vivify_lrat(200, false, deadline) {
                                return SolveStatus::Unsat;
                            }
                        }
                    } else if self.lrat.is_none()
                        && self.proof.is_none()
                        && assumptions.is_empty()
                    {
                        if self.stats.conflicts >= next_inproc {
                            next_inproc = self.stats.conflicts + inproc_span;
                            inproc_span = (inproc_span.saturating_mul(3) / 2).min(12_000);
                            if !self.subsume_and_strengthen_fast(20_000, deadline) {
                                return SolveStatus::Unsat;
                            }
                            if !self.vivify_fast(200, false, deadline) {
                                return SolveStatus::Unsat;
                            }
                            next_vivify = self.stats.conflicts + vivify_span;
                        } else if self.stats.conflicts >= next_vivify {
                            next_vivify = self.stats.conflicts + vivify_span;
                            vivify_span = (vivify_span.saturating_mul(3) / 2).min(vivify_max);
                            if !self.vivify_fast(200, false, deadline) {
                                return SolveStatus::Unsat;
                            }
                        }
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
                        if let Some(out) = core {
                            self.failed_assumptions(p, out);
                        }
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
                        self.reconstruct_bve_model();
                        return SolveStatus::Sat;
                    }
                }
            }
        }
    }

    pub fn solve(&mut self) -> SolveStatus {
        self.solve_with_assumptions(&[], None)
    }

    /// Independent sanity check: verify every stored non-deleted clause (and any BVE-eliminated
    /// irredundant clauses after model reconstruction) is satisfied by current model.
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
        for (_, saved_clauses) in &self.bve_stack {
            for cl in saved_clauses {
                if !cl.iter().any(|&lit| self.lit_val(lit) == 1) {
                    return false;
                }
            }
        }
        // Also check all inline binary clauses via binary watch lists.
        for (lit_raw, ws) in self.bin_watches.iter().enumerate() {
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
