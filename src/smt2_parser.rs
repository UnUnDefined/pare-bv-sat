//! Fast, zero-dependency `QF_BV` SMT-LIB2 reader and FRAIG-accelerated solver.
//!
//! Designed specifically for flat SSA SMT-LIB2 emitted by `UnUnDefined/pare`'s
//! `tools/pare_x86_core/solver.py` (`Printer`) as well as general Z3-printed `QF_BV`
//! queries (including arbitrary-width `1..=4096+` bit-vectors, `|quoted|` symbols,
//! `(_ bvN W)` constants exceeding `u64`, `#x`/`#b` literals, `define-fun`, `let`,
//! and strict SMT-LIB2 shift/division semantics).

use std::collections::{BTreeMap, HashMap, HashSet};
use std::time::{Duration, Instant};

use crate::aig::{
    Gate, Signal, coi_partition_and_solve_opts, eval_sig_sim, simulate_circuit_256,
};
use crate::bv::{Bv, BvSolver, bits_to_hex_string};
use crate::sat::{Lit, SolveStatus};
use crate::smt2_ring::{BvMeta, RingPoly, RingTable, U256, UInterval};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModelVal {
    Bool(bool),
    BvHex(String),
}

/// Controls wave-leveled lane coalescing and opt-in hard step/byte caps in `build_cut_plan`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CutPlanOptions {
    /// Max independent wide (`>= 32`-bit) lane cuts to coalesce into one wave script.
    /// Default: `1` (optimal for in-process solvers); pass `2`–`4` for subprocess-based solvers
    /// to cut process-spawn overhead on AVX-512 (`16×32`) proofs!
    pub coalesce_lane_group: usize,
    /// Optional soft cap on total cut-plan lemma scripts (`0` = auto). When `> 0`, widens lane
    /// grouping as needed to stay near this step budget.
    pub coalesce_max_steps: usize,
    /// Opt-in hard upper bound on total emitted `cut_plan` steps (including the final reduced
    /// goal). Default: `0` (legacy unbounded behavior). When `> 0`, strictly guarantees
    /// `cut_plan.len() <= hard_max_cut_steps` via O(N+E) wave leveling, wave striding/packing,
    /// and frontier abstraction before SMT-LIB2 string serialization (or cleanly returns an
    /// empty `cut_plan` with `cut_plan_capped = true` if no valid plan can fit, e.g. cap == 1).
    pub hard_max_cut_steps: usize,
    /// Opt-in hard total byte budget across all emitted `cut_plan` SMT-LIB2 scripts combined.
    /// Default: `0` (unlimited). When `> 0`, aborts string serialization immediately once the
    /// cumulative byte count would exceed `max_cut_plan_bytes`, returning `cut_plan = []` and
    /// `cut_plan_capped = true`.
    pub max_cut_plan_bytes: usize,
}

impl Default for CutPlanOptions {
    fn default() -> Self {
        Self {
            coalesce_lane_group: 1,
            coalesce_max_steps: 0,
            hard_max_cut_steps: 0,
            max_cut_plan_bytes: 0,
        }
    }
}

/// An untrusted structural/simulation-discovered cut lemma `(= lhs rhs)` ordered
/// bottom-up in SSA definition order so a second independent solver (e.g. Bitwuzla
/// or Yices2) can prove the inductive chain `cut_1, cut_2, ..., final_goal` with
/// zero trust in the cut finder.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CutLemma {
    pub lhs: String,
    pub rhs: String,
    /// Bit-vector width (`0` for `Bool`).
    pub width: usize,
    /// `true` if `lhs` and `rhs` already collapsed to identical AIG signals via
    /// structural hashing / GF(2) / Baugh-Wooley; `false` if matched by 256-pattern simulation.
    pub structural_match: bool,
}

#[derive(Debug, Clone)]
pub struct Smt2SolveResult {
    pub status: SolveStatus,
    pub elapsed_us: u128,
    pub model: BTreeMap<String, ModelVal>,
    pub fraig_merges: usize,
    pub fraig_const_merges: usize,
    pub fraig_sat_checks: usize,
    pub aig_nodes: usize,
    pub dead_defs_sliced: usize,
    pub cuts: Vec<CutLemma>,
    /// Self-contained minimal SMT-LIB2 sub-queries (`[lemma_0, ..., reduced_goal]`) using
    /// bottom-up symbol substitution so a second solver (Bitwuzla/Yices2) can verify all
    /// sub-lemmas independently (even in parallel) with zero trust in `pare-bv-sat`.
    pub cut_plan: Vec<String>,
    /// `true` when an opt-in hard cut-plan cap (`hard_max_cut_steps` or `max_cut_plan_bytes`)
    /// triggered wave striding or early abort of `cut_plan` serialization.
    pub cut_plan_capped: bool,
    pub reason: Option<String>,
}

#[derive(Debug, Clone)]
pub(crate) enum ArrayVal {
    /// Uninterpreted base array `id` mapping `BitVec(key_w) -> Bool | BitVec(val_w)`.
    Base {
        id: u32,
        key_w: usize,
        val_is_bool: bool,
        val_w: usize,
    },
    /// Persistent functional write `store(prev, idx, val)`.
    Store {
        prev: Box<ArrayVal>,
        idx: Bv,
        val: Box<TermVal>,
    },
    /// Conditional array mux `ite(cond, then_arr, else_arr)`.
    Ite {
        cond: Signal,
        then_arr: Box<ArrayVal>,
        else_arr: Box<ArrayVal>,
    },
}

impl ArrayVal {
    pub(crate) fn key_width(&self) -> usize {
        match self {
            ArrayVal::Base { key_w, .. } => *key_w,
            ArrayVal::Store { prev, .. } => prev.key_width(),
            ArrayVal::Ite { then_arr, .. } => then_arr.key_width(),
        }
    }

    pub(crate) fn val_spec(&self) -> (bool, usize) {
        match self {
            ArrayVal::Base {
                val_is_bool, val_w, ..
            } => (*val_is_bool, *val_w),
            ArrayVal::Store { prev, .. } => prev.val_spec(),
            ArrayVal::Ite { then_arr, .. } => then_arr.val_spec(),
        }
    }
}

#[derive(Debug, Clone)]
pub(crate) enum TermVal {
    Bool(Signal),
    Bv(Bv),
    Array(ArrayVal),
}

impl TermVal {
    pub(crate) fn as_bool(&self) -> Result<Signal, String> {
        match self {
            TermVal::Bool(s) => Ok(*s),
            TermVal::Bv(b) => Err(format!("expected Bool, got BitVec({})", b.width())),
            TermVal::Array(_) => Err("expected Bool, got Array".to_string()),
        }
    }

    pub(crate) fn as_bv(&self) -> Result<&Bv, String> {
        match self {
            TermVal::Bv(b) => Ok(b),
            TermVal::Bool(_) => Err("expected BitVec, got Bool".to_string()),
            TermVal::Array(_) => Err("expected BitVec, got Array".to_string()),
        }
    }

    pub(crate) fn as_array(&self) -> Result<&ArrayVal, String> {
        match self {
            TermVal::Array(a) => Ok(a),
            TermVal::Bool(_) => Err("expected Array, got Bool".to_string()),
            TermVal::Bv(b) => Err(format!("expected Array, got BitVec({})", b.width())),
        }
    }

    pub(crate) fn is_const(&self) -> bool {
        match self {
            TermVal::Bool(s) => s.is_const(),
            TermVal::Bv(bv) => bv.bits.iter().all(|s| s.is_const()),
            TermVal::Array(_) => false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum DeclSort {
    Bool,
    BitVec(usize),
    Array {
        key_w: usize,
        val_is_bool: bool,
        val_w: usize,
    },
}

#[derive(Debug, Clone)]
pub(crate) struct UfSig {
    pub(crate) id: u32,
    pub(crate) arg_sorts: Vec<DeclSort>,
    pub(crate) ret_sort: DeclSort,
}

/// One Ackermannized base-array read or UF call site for lazy CEGAR congruence enforcement.
#[derive(Debug, Clone)]
pub(crate) struct AckSite {
    /// Group key: `(is_uf, symbol_id)` so all reads of base array `k` share one group and
    /// all calls to UF `f` share one group.
    group_key: (bool, u32),
    /// Argument bit-vectors / Bool signals (`[idx]` for array reads, `[arg0, ...]` for UF calls).
    args: Vec<TermVal>,
    /// Fresh bit-vector / Bool placeholder representing the read/call output.
    res: TermVal,
}

const MAX_ACKERMANN_SITES: usize = 64;

#[derive(Debug, Clone, Copy)]
pub(crate) enum UnsignedCmp {
    Ult,
    Ule,
    Ugt,
    Uge,
}

// ---------------------------------------------------------------------------
// Fast Iterative S-Expression Arena Parser (zero stack overflow on huge DAGs)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum Sexp<'a> {
    Atom(&'a str),
    Quoted(&'a str),
    List(Vec<Sexp<'a>>),
}

impl<'a> Sexp<'a> {
    fn sym(&self) -> Option<&'a str> {
        match self {
            Sexp::Atom(s) | Sexp::Quoted(s) => Some(*s),
            Sexp::List(_) => None,
        }
    }

    fn as_list(&self) -> Option<&[Sexp<'a>]> {
        match self {
            Sexp::List(v) => Some(v),
            _ => None,
        }
    }
}

struct Lexer<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

#[derive(Debug, Clone, Copy)]
enum Tok<'a> {
    LParen,
    RParen,
    Atom(&'a str),
    Quoted(&'a str),
}

impl<'a> Lexer<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws_and_comments(&mut self) {
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_whitespace() {
                self.pos += 1;
            } else if b == b';' {
                while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
                    self.pos += 1;
                }
            } else {
                break;
            }
        }
    }

    fn next_tok(&mut self) -> Result<Option<Tok<'a>>, String> {
        self.skip_ws_and_comments();
        if self.pos >= self.bytes.len() {
            return Ok(None);
        }
        let b = self.bytes[self.pos];
        match b {
            b'(' => {
                self.pos += 1;
                Ok(Some(Tok::LParen))
            }
            b')' => {
                self.pos += 1;
                Ok(Some(Tok::RParen))
            }
            b'|' => {
                self.pos += 1;
                let start = self.pos;
                while self.pos < self.bytes.len() && self.bytes[self.pos] != b'|' {
                    self.pos += 1;
                }
                if self.pos >= self.bytes.len() {
                    return Err("unterminated |quoted| symbol".to_string());
                }
                let s = &self.src[start..self.pos];
                self.pos += 1;
                Ok(Some(Tok::Quoted(s)))
            }
            b'"' => {
                self.pos += 1;
                let start = self.pos;
                while self.pos < self.bytes.len() {
                    if self.bytes[self.pos] == b'"' {
                        if self.bytes.get(self.pos + 1) == Some(&b'"') {
                            self.pos += 2;
                            continue;
                        }
                        let s = &self.src[start..self.pos];
                        self.pos += 1;
                        return Ok(Some(Tok::Atom(s)));
                    }
                    self.pos += 1;
                }
                Err("unterminated string literal".to_string())
            }
            _ => {
                let start = self.pos;
                while self.pos < self.bytes.len() {
                    let c = self.bytes[self.pos];
                    if c.is_ascii_whitespace() || matches!(c, b'(' | b')' | b';') {
                        break;
                    }
                    self.pos += 1;
                }
                Ok(Some(Tok::Atom(&self.src[start..self.pos])))
            }
        }
    }
}

/// Parse all top-level SMT-LIB2 commands iteratively (no call-stack recursion).
fn parse_commands<'a>(src: &'a str) -> Result<Vec<Sexp<'a>>, String> {
    let mut lex = Lexer::new(src);
    let mut commands = Vec::new();
    let mut stack: Vec<Vec<Sexp<'a>>> = Vec::new();

    while let Some(tok) = lex.next_tok()? {
        match tok {
            Tok::LParen => {
                stack.push(Vec::new());
            }
            Tok::RParen => {
                let finished = stack
                    .pop()
                    .ok_or_else(|| "unexpected ')' in SMT-LIB2 input".to_string())?;
                let node = Sexp::List(finished);
                if let Some(parent) = stack.last_mut() {
                    parent.push(node);
                } else {
                    commands.push(node);
                }
            }
            Tok::Atom(s) => {
                let node = Sexp::Atom(s);
                if let Some(parent) = stack.last_mut() {
                    parent.push(node);
                } else {
                    commands.push(node);
                }
            }
            Tok::Quoted(s) => {
                let node = Sexp::Quoted(s);
                if let Some(parent) = stack.last_mut() {
                    parent.push(node);
                } else {
                    commands.push(node);
                }
            }
        }
    }
    if !stack.is_empty() {
        return Err("unclosed '(' in SMT-LIB2 input".to_string());
    }
    Ok(commands)
}

// ---------------------------------------------------------------------------
// SMT-LIB2 QF_BV Lowerer
// ---------------------------------------------------------------------------

pub(crate) struct UnsupportedTheory(pub(crate) String);

pub(crate) enum LowerError {
    Unsupported(UnsupportedTheory),
    Parse(String),
}

impl From<String> for LowerError {
    fn from(s: String) -> Self {
        LowerError::Parse(s)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum OwnedSexp {
    Atom(String),
    Quoted(String),
    List(Vec<OwnedSexp>),
}

impl OwnedSexp {
    fn from_sexp(s: &Sexp<'_>) -> Self {
        match s {
            Sexp::Atom(a) => OwnedSexp::Atom((*a).to_string()),
            Sexp::Quoted(q) => OwnedSexp::Quoted((*q).to_string()),
            Sexp::List(v) => OwnedSexp::List(v.iter().map(OwnedSexp::from_sexp).collect()),
        }
    }

    fn to_sexp(&self) -> Sexp<'_> {
        match self {
            OwnedSexp::Atom(a) => Sexp::Atom(a.as_str()),
            OwnedSexp::Quoted(q) => Sexp::Quoted(q.as_str()),
            OwnedSexp::List(v) => Sexp::List(v.iter().map(OwnedSexp::to_sexp).collect()),
        }
    }
}

#[derive(Debug, Clone)]
struct MacroDef {
    params: Vec<String>,
    body: OwnedSexp,
}

pub(crate) struct Smt2Ctx {
    pub(crate) solver: BvSolver,
    /// Declared free variables (name -> TermVal) preserved for model extraction.
    pub(crate) declared: Vec<(String, TermVal)>,
    /// Global term environment (declared consts + 0-arg define-funs).
    globals: HashMap<String, TermVal>,
    /// Declared non-nullary uninterpreted functions (name -> UfSig).
    ufs: HashMap<String, UfSig>,
    /// Parameterized define-fun macros.
    macros: HashMap<String, MacroDef>,
    /// Lexical `let` / macro-parameter scopes.
    scopes: Vec<HashMap<String, TermVal>>,
    pub(crate) assertions: Vec<Signal>,
    /// Monotonic IDs for distinct base arrays and UFs (never reused across push/pop).
    next_array_id: u32,
    pub(crate) next_uf_id: u32,
    /// Ackermannized base-array read sites and UF call sites for lazy CEGAR congruence.
    pub(crate) ack_sites: Vec<AckSite>,
    /// Structural memoization cache for identical base-array reads / UF calls.
    ack_memo: HashMap<((bool, u32), Vec<Vec<Signal>>), TermVal>,
    /// Exact mod-2^w commutative-ring normalizer + carry-chain tracker (width <= 256).
    /// Gated off automatically on huge pure-bitwise/XOR SIMD miters (`>= 100 KB`, 0 `bvmul`).
    pub(crate) enable_ring: bool,
    ring: RingTable,
    bv_meta: HashMap<Vec<Signal>, BvMeta>,
    /// Incremental 256-pattern word-level cut proving across `define-fun`s and `bvmul` operands
    /// (one-shot `solve_smt2` only).
    pub(crate) enable_word_cuts: bool,
    sim_nodes: Vec<[u64; 4]>,
    word_sim_buckets: HashMap<(usize, u64, u64), Vec<Bv>>,
    pub(crate) word_cut_checks: usize,
    pub(crate) word_cut_merges: usize,
    pub(crate) word_cut_deadline: Option<Instant>,
    /// Precondition-derived unsigned variable intervals (only used in one-shot `solve_smt2`).
    pub(crate) var_bounds: HashMap<String, UInterval>,
    /// Set true while lowering top-level var-vs-const precondition assertions so SAT models
    /// always keep those constraints enforced!
    pub(crate) bypass_interval_cmp: bool,
    /// Memoize `(a, b) -> (q, r)` for `bvudiv`/`bvurem` and `bvsdiv`/`bvsrem`.
    udiv_cache: HashMap<(Vec<Signal>, Vec<Signal>), (Bv, Bv)>,
    sdiv_cache: HashMap<(Vec<Signal>, Vec<Signal>), (Bv, Bv)>,
    /// Exact quotient-remainder inverse table: `(q.bits, d.bits) -> (a, r)` so `bvmul(q, d)`
    /// collapses directly to `bvsub(a, r)` without building a Wallace multiplier!
    div_mul_shortcuts: HashMap<(Vec<Signal>, Vec<Signal>), (Bv, Bv)>,
    /// Non-overflowing product provenance: `(q * d).bits -> (q, d, no_uoverflow)`.
    mul_provenance: HashMap<Vec<Signal>, (Bv, Bv, bool)>,
    /// Non-overflowing multiply-add provenance: `(q * d + r).bits -> (q, d, r, no_uoverflow)`.
    mul_add_provenance: HashMap<Vec<Signal>, (Bv, Bv, Bv, bool)>,
}

impl Smt2Ctx {
    pub(crate) fn new() -> Self {
        Self {
            solver: BvSolver::new(64),
            declared: Vec::new(),
            globals: HashMap::new(),
            ufs: HashMap::new(),
            macros: HashMap::new(),
            scopes: Vec::new(),
            assertions: Vec::new(),
            next_array_id: 0,
            next_uf_id: 0,
            ack_sites: Vec::new(),
            ack_memo: HashMap::new(),
            enable_ring: true,
            ring: RingTable::new(),
            bv_meta: HashMap::new(),
            enable_word_cuts: false,
            sim_nodes: vec![[0u64; 4]],
            word_sim_buckets: HashMap::new(),
            word_cut_checks: 0,
            word_cut_merges: 0,
            word_cut_deadline: None,
            var_bounds: HashMap::new(),
            bypass_interval_cmp: false,
            udiv_cache: HashMap::new(),
            sdiv_cache: HashMap::new(),
            div_mul_shortcuts: HashMap::new(),
            mul_provenance: HashMap::new(),
            mul_add_provenance: HashMap::new(),
        }
    }

    fn get_meta(&mut self, bv: &Bv) -> BvMeta {
        let w = bv.width();
        if !self.enable_ring || w > 256 {
            return BvMeta::none();
        }
        if let Some(m) = self.bv_meta.get(&bv.bits) {
            return m.clone();
        }
        if let Some(cbits) = bv.as_const_bits() {
            if let Some(v) = U256::from_bool_bits(&cbits) {
                return BvMeta {
                    interval: Some(UInterval::exact(v)),
                    poly: Some(RingPoly::constant(w, v)),
                    slice_of: None,
                    src_id: None,
                };
            }
        }
        let iv = UInterval::full(w).tighten_known_bits(bv);
        let aid = self.ring.atom_for(bv);
        BvMeta {
            interval: Some(iv),
            poly: Some(RingPoly::atom(w, aid)),
            slice_of: None,
            src_id: None,
        }
    }

    fn record_meta(&mut self, bv: &Bv, meta: BvMeta) {
        if self.enable_ring
            && bv.width() <= 256
            && (meta.poly.is_some() || meta.interval.is_some() || meta.slice_of.is_some())
        {
            if let Some(ref p) = meta.poly {
                self.ring.register_poly(p, bv);
            }
            self.bv_meta.insert(bv.bits.clone(), meta);
        }
    }

    /// Exact algebraic CSE via `RingTable::poly_canon`:
    /// if `poly` is a known constant or already has a canonical lowered `Bv` representative,
    /// return it directly (merging tighter interval / `no_uoverflow` metadata) with zero extra gates!
    fn try_ring_canon(&mut self, poly: &RingPoly, interval: Option<UInterval>) -> Option<Bv> {
        if !self.enable_ring || poly.width > 256 {
            return None;
        }
        if let Some(c) = poly.as_const() {
            let cbv = c.to_bv(poly.width);
            self.record_meta(
                &cbv,
                BvMeta {
                    interval: Some(UInterval::exact(c)),
                    poly: Some(RingPoly::constant(poly.width, c)),
                    slice_of: None,
                    src_id: None,
                },
            );
            return Some(cbv);
        }
        let rep = self.ring.lookup_poly(poly)?;
        if let Some(existing) = self.bv_meta.get_mut(&rep.bits) {
            if let (Some(iv_old), Some(iv_new)) = (existing.interval, interval) {
                let lo = iv_old.lo.max(iv_new.lo);
                let hi = iv_old.hi.min(iv_new.hi);
                if lo <= hi {
                    existing.interval = Some(UInterval { lo, hi });
                }
            }
            if poly.no_uoverflow {
                if let Some(ref mut ep) = existing.poly {
                    ep.no_uoverflow = true;
                }
            }
        }
        Some(rep)
    }

    fn extend_sim_nodes(&mut self) {
        let c = &self.solver.circuit;
        let target = c.num_nodes();
        if self.sim_nodes.len() >= target {
            return;
        }
        let start = self.sim_nodes.len();
        self.sim_nodes.resize(target, [0u64; 4]);
        for idx in start..target {
            self.sim_nodes[idx] = match c.gate(idx) {
                Gate::ConstFalse => [0u64; 4],
                Gate::Input(id) => {
                    // Deterministic 256-bit pattern with x86-edge bytes in word 0 + SplitMix64 in words 1..3.
                    let mut st = (id as u64).wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15);
                    let mut next = || {
                        st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
                        let mut z = st;
                        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
                        z ^ (z >> 31)
                    };
                    let mut w0 = next();
                    // Inject structured x86 edge patterns into low 8 bits of word 0:
                    let b = (id & 7) as usize;
                    let edge_bytes: [u8; 8] = [0x00, 0xFF, 0x80, 0x7F, 0x01, 0x55, 0xAA, 0x0F];
                    let mut edge_mask = 0u64;
                    for (k, &eb) in edge_bytes.iter().enumerate() {
                        if ((eb >> b) & 1) != 0 {
                            edge_mask |= 1u64 << k;
                        }
                    }
                    w0 = (w0 & !0xFF) | edge_mask;
                    [w0, next(), next(), next()]
                }
                Gate::And(a, b) => {
                    let va = eval_sig_sim(&self.sim_nodes, a);
                    let vb = eval_sig_sim(&self.sim_nodes, b);
                    [va[0] & vb[0], va[1] & vb[1], va[2] & vb[2], va[3] & vb[3]]
                }
                Gate::Xor(a, b) => {
                    let va = eval_sig_sim(&self.sim_nodes, a);
                    let vb = eval_sig_sim(&self.sim_nodes, b);
                    [va[0] ^ vb[0], va[1] ^ vb[1], va[2] ^ vb[2], va[3] ^ vb[3]]
                }
                Gate::Ite(cond, t, e) => {
                    let vc = eval_sig_sim(&self.sim_nodes, cond);
                    let vt = eval_sig_sim(&self.sim_nodes, t);
                    let ve = eval_sig_sim(&self.sim_nodes, e);
                    [
                        (vc[0] & vt[0]) | (!vc[0] & ve[0]),
                        (vc[1] & vt[1]) | (!vc[1] & ve[1]),
                        (vc[2] & vt[2]) | (!vc[2] & ve[2]),
                        (vc[3] & vt[3]) | (!vc[3] & ve[3]),
                    ]
                }
            };
        }
    }

    fn hash_bv_sim(&self, bv: &Bv) -> (u64, u64) {
        let mut h1: u64 = 0x517C_C1B7_2722_0A95;
        let mut h2: u64 = 0x9E37_79B9_7F4A_7C15;
        for &s in &bv.bits {
            for x in eval_sig_sim(&self.sim_nodes, s) {
                h1 = (h1 ^ x).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                h1 ^= h1 >> 31;
                h2 = h2.rotate_left(13).wrapping_add(x ^ 0x94D0_49BB_1331_11EB);
            }
        }
        (h1, h2)
    }

    fn bvs_match_sim(&self, a: &Bv, b: &Bv) -> bool {
        a.bits.len() == b.bits.len()
            && a.bits
                .iter()
                .zip(&b.bits)
                .all(|(&sa, &sb)| eval_sig_sim(&self.sim_nodes, sa) == eval_sig_sim(&self.sim_nodes, sb))
    }

    fn cone_exceeds_limit(&self, root: Signal, limit: usize) -> bool {
        let c = &self.solver.circuit;
        let mut seen: HashSet<usize> = HashSet::with_capacity(256);
        let mut stack = vec![root.node()];
        while let Some(n) = stack.pop() {
            if n == 0 || !seen.insert(n) {
                continue;
            }
            if seen.len() > limit {
                return true;
            }
            match c.gate(n) {
                Gate::ConstFalse | Gate::Input(_) => {}
                Gate::And(a, b) | Gate::Xor(a, b) => {
                    stack.push(a.node());
                    stack.push(b.node());
                }
                Gate::Ite(cond, t, e) => {
                    stack.push(cond.node());
                    stack.push(t.node());
                    stack.push(e.node());
                }
            }
        }
        false
    }

    pub(crate) fn register_word_candidate(&mut self, bv: &Bv) {
        let w = bv.width();
        if !self.enable_word_cuts || w < 16 || w > 128 || bv.bits.iter().all(|s| s.is_const()) {
            return;
        }
        self.extend_sim_nodes();
        let (h1, h2) = self.hash_bv_sim(bv);
        let entry = self.word_sim_buckets.entry((w, h1, h2)).or_default();
        if entry.len() < 4 && !entry.iter().any(|e| e.bits == bv.bits) {
            entry.push(bv.clone());
        }
    }

    /// Word-level `bvmul` operand cut proving:
    /// if an earlier BV `rep` matches `bv` on all 256 x86-edge simulation patterns AND proves
    /// unconditionally equal (`(distinct bv rep)` UNSAT within a small isolated SAT conflict
    /// budget), replace `bv` with `rep` IMMEDIATELY before building a Wallace multiplier!
    fn try_canonicalize_word(
        &mut self,
        bv: Bv,
        min_w: usize,
        max_w: usize,
        conflict_cap: u64,
    ) -> Bv {
        const MAX_WORD_CUT_CHECKS: usize = 64;
        const MAX_WORD_CUT_NODES: usize = 80_000;
        const MAX_CONE_NODES: usize = 6_000;

        let w = bv.width();
        if !self.enable_word_cuts
            || w < min_w
            || w > max_w
            || self.word_cut_checks >= MAX_WORD_CUT_CHECKS
            || self.solver.circuit.num_nodes() > MAX_WORD_CUT_NODES
            || bv.bits.iter().all(|s| s.is_const())
        {
            return bv;
        }
        if let Some(dl) = self.word_cut_deadline {
            if Instant::now() >= dl {
                return bv;
            }
        }
        self.extend_sim_nodes();
        let (h1, h2) = self.hash_bv_sim(&bv);
        let candidates: Vec<Bv> = match self.word_sim_buckets.get(&(w, h1, h2)) {
            Some(v) => v.clone(),
            None => {
                self.word_sim_buckets.insert((w, h1, h2), vec![bv.clone()]);
                return bv;
            }
        };
        for rep in &candidates {
            if rep.bits == bv.bits {
                return bv;
            }
            if !self.bvs_match_sim(&bv, rep) {
                continue;
            }
            if self.word_cut_checks >= MAX_WORD_CUT_CHECKS {
                break;
            }
            let diff = self.solver.bv_eq(&bv, rep).inv();
            if diff == Signal::FALSE {
                return rep.clone();
            }
            if diff == Signal::TRUE {
                continue;
            }
            if self.cone_exceeds_limit(diff, MAX_CONE_NODES) {
                continue;
            }
            self.word_cut_checks += 1;
            // Isolated tiny SAT check on ONLY the cone of `diff` (unconditional equivalence!).
            let mut probe_sat = crate::sat::SatSolver::new();
            let mut probe_low = crate::aig::TseitinLowerer::new(&mut probe_sat);
            let lit = probe_low.lower(&self.solver.circuit, &mut probe_sat, diff);
            let proved = if !probe_sat.add_unit(lit) {
                true
            } else {
                probe_sat.solve_with_assumptions_deadline(
                    &[],
                    Some(conflict_cap),
                    self.word_cut_deadline,
                ) == SolveStatus::Unsat
            };
            if proved {
                // Unconditionally identical! Merge entire word in one shot before FRAIG/bvmul!
                self.word_cut_merges += w;
                if self.enable_ring {
                    let m_rep = self.get_meta(rep);
                    self.record_meta(&bv, m_rep);
                }
                return rep.clone();
            }
        }
        let bucket = self.word_sim_buckets.entry((w, h1, h2)).or_default();
        if bucket.len() < 4 && !bucket.iter().any(|e| e.bits == bv.bits) {
            bucket.push(bv.clone());
        }
        bv
    }

    fn lookup(&self, name: &str) -> Option<TermVal> {
        for scope in self.scopes.iter().rev() {
            if let Some(v) = scope.get(name) {
                return Some(v.clone());
            }
        }
        self.globals.get(name).cloned()
    }

    fn parse_sort(&self, sexp: &Sexp<'_>) -> Result<DeclSort, LowerError> {
        match sexp {
            Sexp::Atom("Bool") | Sexp::Quoted("Bool") => Ok(DeclSort::Bool),
            Sexp::List(items) if items.len() == 3 && items[0].sym() == Some("_") && items[1].sym() == Some("BitVec") => {
                let w: usize = items[2]
                    .sym()
                    .ok_or_else(|| "expected BitVec width numeral".to_string())?
                    .parse()
                    .map_err(|_| "invalid BitVec width".to_string())?;
                if w == 0 {
                    return Err(LowerError::Parse("BitVec width must be >= 1".to_string()));
                }
                Ok(DeclSort::BitVec(w))
            }
            Sexp::List(items) if items.len() == 3 && items[0].sym() == Some("Array") => {
                let key_sort = self.parse_sort(&items[1])?;
                let val_sort = self.parse_sort(&items[2])?;
                let DeclSort::BitVec(key_w) = key_sort else {
                    return Err(LowerError::Unsupported(UnsupportedTheory(
                        "only BitVec-indexed arrays (Array (_ BitVec K) (_ BitVec V | Bool)) are supported"
                            .to_string(),
                    )));
                };
                match val_sort {
                    DeclSort::Bool => Ok(DeclSort::Array {
                        key_w,
                        val_is_bool: true,
                        val_w: 1,
                    }),
                    DeclSort::BitVec(val_w) => Ok(DeclSort::Array {
                        key_w,
                        val_is_bool: false,
                        val_w,
                    }),
                    DeclSort::Array { .. } => Err(LowerError::Unsupported(UnsupportedTheory(
                        "nested Array sorts are not supported in bounded QF_ABV engine".to_string(),
                    ))),
                }
            }
            other => Err(LowerError::Unsupported(UnsupportedTheory(format!(
                "unsupported sort: {other:?}"
            )))),
        }
    }

    pub(crate) fn declare_var(&mut self, name: &str, sort: DeclSort) -> Option<TermVal> {
        let val = match sort {
            DeclSort::Bool => TermVal::Bool(self.solver.circuit.new_input()),
            DeclSort::BitVec(w) => {
                let mut bits = Vec::with_capacity(w);
                for _ in 0..w {
                    bits.push(self.solver.circuit.new_input());
                }
                let bv = Bv { bits };
                if self.enable_ring && w <= 256 {
                    let iv = self
                        .var_bounds
                        .get(name)
                        .copied()
                        .unwrap_or_else(|| UInterval::full(w));
                    let aid = self.ring.atom_for(&bv);
                    self.record_meta(
                        &bv,
                        BvMeta {
                            interval: Some(iv),
                            poly: Some(RingPoly::atom(w, aid)),
                            slice_of: None,
                            src_id: None,
                        },
                    );
                }
                TermVal::Bv(bv)
            }
            DeclSort::Array {
                key_w,
                val_is_bool,
                val_w,
            } => {
                let id = self.next_array_id;
                self.next_array_id += 1;
                TermVal::Array(ArrayVal::Base {
                    id,
                    key_w,
                    val_is_bool,
                    val_w,
                })
            }
        };
        if !matches!(val, TermVal::Array(_)) {
            self.declared.push((name.to_string(), val.clone()));
        }
        self.globals.insert(name.to_string(), val)
    }

    fn declare_uf(
        &mut self,
        name: &str,
        arg_sexps: &[Sexp<'_>],
        ret_sexp: &Sexp<'_>,
    ) -> Result<Option<UfSig>, LowerError> {
        let mut arg_sorts = Vec::with_capacity(arg_sexps.len());
        for s in arg_sexps {
            let sort = self.parse_sort(s)?;
            if matches!(sort, DeclSort::Array { .. }) {
                return Err(LowerError::Unsupported(UnsupportedTheory(format!(
                    "uninterpreted function '{name}' with Array argument sort not supported"
                ))));
            }
            arg_sorts.push(sort);
        }
        let ret_sort = self.parse_sort(ret_sexp)?;
        if matches!(ret_sort, DeclSort::Array { .. }) {
            return Err(LowerError::Unsupported(UnsupportedTheory(format!(
                "uninterpreted function '{name}' with Array return sort not supported"
            ))));
        }
        let id = self.next_uf_id;
        self.next_uf_id += 1;
        Ok(self.ufs.insert(
            name.to_string(),
            UfSig {
                id,
                arg_sorts,
                ret_sort,
            },
        ))
    }

    fn ack_key_for(group_key: (bool, u32), args: &[TermVal]) -> Option<((bool, u32), Vec<Vec<Signal>>)> {
        let mut sigs = Vec::with_capacity(args.len());
        for a in args {
            match a {
                TermVal::Bool(s) => sigs.push(vec![*s]),
                TermVal::Bv(bv) => sigs.push(bv.bits.clone()),
                TermVal::Array(_) => return None,
            }
        }
        Some((group_key, sigs))
    }

    pub(crate) fn declare_var_direct(&mut self, name: &str, sort: DeclSort) -> TermVal {
        let val = match sort {
            DeclSort::Bool => TermVal::Bool(self.solver.circuit.new_input()),
            DeclSort::BitVec(w) => {
                let mut bits = Vec::with_capacity(w);
                for _ in 0..w {
                    bits.push(self.solver.circuit.new_input());
                }
                let bv = Bv { bits };
                if self.enable_ring && w <= 256 {
                    let iv = self
                        .var_bounds
                        .get(name)
                        .copied()
                        .unwrap_or_else(|| UInterval::full(w));
                    let aid = self.ring.atom_for(&bv);
                    self.record_meta(
                        &bv,
                        BvMeta {
                            interval: Some(iv),
                            poly: Some(RingPoly::atom(w, aid)),
                            slice_of: None,
                            src_id: None,
                        },
                    );
                }
                TermVal::Bv(bv)
            }
            DeclSort::Array {
                key_w,
                val_is_bool,
                val_w,
            } => {
                let id = self.next_array_id;
                self.next_array_id += 1;
                TermVal::Array(ArrayVal::Base {
                    id,
                    key_w,
                    val_is_bool,
                    val_w,
                })
            }
        };
        if !matches!(val, TermVal::Array(_)) {
            self.declared.push((name.to_string(), val.clone()));
        }
        val
    }

    pub(crate) fn ackermann_apply(
        &mut self,
        group_key: (bool, u32),
        args: Vec<TermVal>,
        ret_sort: DeclSort,
    ) -> Result<TermVal, LowerError> {
        let Some(memo_key) = Self::ack_key_for(group_key, &args) else {
            return Err(LowerError::Unsupported(UnsupportedTheory(
                "higher-order array argument not supported".to_string(),
            )));
        };
        if let Some(existing) = self.ack_memo.get(&memo_key) {
            return Ok(existing.clone());
        }
        if self.ack_sites.len() >= MAX_ACKERMANN_SITES {
            return Err(LowerError::Unsupported(UnsupportedTheory(format!(
                "bounded QF_AUFBV Ackermann site cap ({MAX_ACKERMANN_SITES}) exceeded"
            ))));
        }
        let res = match ret_sort {
            DeclSort::Bool => TermVal::Bool(self.solver.circuit.new_input()),
            DeclSort::BitVec(w) => {
                let mut bits = Vec::with_capacity(w);
                for _ in 0..w {
                    bits.push(self.solver.circuit.new_input());
                }
                let bv = Bv { bits };
                if self.enable_ring && w <= 256 {
                    let aid = self.ring.atom_for(&bv);
                    self.record_meta(
                        &bv,
                        BvMeta {
                            interval: Some(UInterval::full(w)),
                            poly: Some(RingPoly::atom(w, aid)),
                            slice_of: None,
                            src_id: None,
                        },
                    );
                }
                TermVal::Bv(bv)
            }
            DeclSort::Array { .. } => {
                return Err(LowerError::Unsupported(UnsupportedTheory(
                    "array-returning UF not supported".to_string(),
                )));
            }
        };
        self.ack_sites.push(AckSite {
            group_key,
            args,
            res: res.clone(),
        });
        self.ack_memo.insert(memo_key, res.clone());
        Ok(res)
    }

    fn rebuild_ack_memo(&mut self) {
        self.ack_memo.clear();
        for site in &self.ack_sites {
            if let Some(key) = Self::ack_key_for(site.group_key, &site.args) {
                self.ack_memo.insert(key, site.res.clone());
            }
        }
    }

    pub(crate) fn has_congruence_pairs(&self) -> bool {
        if self.ack_sites.len() < 2 {
            return false;
        }
        let mut seen: HashSet<(bool, u32)> = HashSet::with_capacity(self.ack_sites.len());
        for s in &self.ack_sites {
            if !seen.insert(s.group_key) {
                return true;
            }
        }
        false
    }

    /// Topologically evaluate every AIG node in `self.solver.circuit` from the current
    /// satisfying assignment in `self.solver.sat` (defaulting unlowered inputs to `false`).
    fn eval_all_nodes_from_sat(&self) -> Vec<bool> {
        let c = &self.solver.circuit;
        let n = c.num_nodes();
        let mut vals = vec![false; n];
        for idx in 1..n {
            vals[idx] = match c.gate(idx) {
                Gate::ConstFalse => false,
                Gate::Input(_) => {
                    let sig = Signal::from_node(idx, false);
                    if let Some(lit) = self.solver.lowerer.try_cached_lit(sig) {
                        self.solver.sat.lit_val(lit) == 1
                    } else {
                        false
                    }
                }
                Gate::And(a, b) => {
                    let va = vals[a.node()] ^ a.is_inv();
                    let vb = vals[b.node()] ^ b.is_inv();
                    va & vb
                }
                Gate::Xor(a, b) => {
                    let va = vals[a.node()] ^ a.is_inv();
                    let vb = vals[b.node()] ^ b.is_inv();
                    va ^ vb
                }
                Gate::Ite(cond, t, e) => {
                    let vc = vals[cond.node()] ^ cond.is_inv();
                    if vc {
                        vals[t.node()] ^ t.is_inv()
                    } else {
                        vals[e.node()] ^ e.is_inv()
                    }
                }
            };
        }
        vals
    }

    fn eval_term_from_nodes(term: &TermVal, node_vals: &[bool]) -> Vec<bool> {
        match term {
            TermVal::Bool(s) => vec![node_vals[s.node()] ^ s.is_inv()],
            TermVal::Bv(bv) => bv
                .bits
                .iter()
                .map(|&s| node_vals[s.node()] ^ s.is_inv())
                .collect(),
            TermVal::Array(_) => Vec::new(),
        }
    }

    /// Scan all `AckSite` pairs within each `(is_uf, symbol_id)` group against the current
    /// SAT model `node_vals`, encoding exact congruence axioms `(!all_args_eq \/ res_eq)`
    /// ONLY for violated pairs (lazy CEGAR Ackermannization).
    fn encode_violated_congruence_axioms(&mut self, node_vals: &[bool]) -> Vec<Signal> {
        let n = self.ack_sites.len();
        if n < 2 {
            return Vec::new();
        }
        let mut groups: HashMap<(bool, u32), Vec<usize>> = HashMap::new();
        for (idx, site) in self.ack_sites.iter().enumerate() {
            groups.entry(site.group_key).or_default().push(idx);
        }
        let mut violated_pairs: Vec<(usize, usize)> = Vec::new();
        for indices in groups.values() {
            if indices.len() < 2 {
                continue;
            }
            let arg_vals: Vec<Vec<Vec<bool>>> = indices
                .iter()
                .map(|&i| {
                    self.ack_sites[i]
                        .args
                        .iter()
                        .map(|a| Self::eval_term_from_nodes(a, node_vals))
                        .collect()
                })
                .collect();
            let res_vals: Vec<Vec<bool>> = indices
                .iter()
                .map(|&i| Self::eval_term_from_nodes(&self.ack_sites[i].res, node_vals))
                .collect();
            for p in 0..indices.len() {
                for q in (p + 1)..indices.len() {
                    if arg_vals[p] == arg_vals[q] && res_vals[p] != res_vals[q] {
                        violated_pairs.push((indices[p], indices[q]));
                    }
                }
            }
        }
        let mut axioms = Vec::with_capacity(violated_pairs.len());
        for (i, j) in violated_pairs {
            let args_i = self.ack_sites[i].args.clone();
            let args_j = self.ack_sites[j].args.clone();
            let res_i = self.ack_sites[i].res.clone();
            let res_j = self.ack_sites[j].res.clone();
            let mut all_args_eq = Signal::TRUE;
            for (ai, aj) in args_i.iter().zip(args_j.iter()) {
                let eq = self.terms_eq_exact(ai, aj);
                all_args_eq = self.solver.circuit.and(all_args_eq, eq);
            }
            let res_eq = self.terms_eq_exact(&res_i, &res_j);
            let impl_sig = self.solver.circuit.or(all_args_eq.inv(), res_eq);
            axioms.push(impl_sig);
        }
        axioms
    }

    fn terms_eq_exact(&mut self, a: &TermVal, b: &TermVal) -> Signal {
        match (a, b) {
            (TermVal::Bool(sa), TermVal::Bool(sb)) => self.solver.circuit.iff(*sa, *sb),
            (TermVal::Bv(ba), TermVal::Bv(bb)) => {
                if ba.bits == bb.bits {
                    Signal::TRUE
                } else {
                    self.solver.bv_eq(ba, bb)
                }
            }
            _ => Signal::FALSE,
        }
    }

    fn lower_term(&mut self, sexp: &Sexp<'_>) -> Result<TermVal, LowerError> {
        match sexp {
            Sexp::Atom("true") => Ok(TermVal::Bool(Signal::TRUE)),
            Sexp::Atom("false") => Ok(TermVal::Bool(Signal::FALSE)),
            Sexp::Atom(s) if s.starts_with("#x") => {
                Ok(TermVal::Bv(Bv::from_hex_str(&s[2..])?))
            }
            Sexp::Atom(s) if s.starts_with("#b") => {
                Ok(TermVal::Bv(Bv::from_bin_str(&s[2..])?))
            }
            Sexp::Atom(s) | Sexp::Quoted(s) => {
                if let Some(v) = self.lookup(s) {
                    return Ok(v);
                }
                Err(LowerError::Parse(format!("unbound symbol '{s}'")))
            }
            Sexp::List(items) => {
                if items.is_empty() {
                    return Err(LowerError::Parse("empty term list".to_string()));
                }

                // Check indexed constant `(_ bvN W)` directly!
                if items.len() == 3 && items[0].sym() == Some("_") {
                    if let Some(bv_tok) = items[1].sym() {
                        if let Some(dec) = bv_tok.strip_prefix("bv") {
                            if !dec.is_empty() && dec.bytes().all(|b| b.is_ascii_digit()) {
                                let w: usize = items[2]
                                    .sym()
                                    .ok_or_else(|| "expected width in (_ bvN W)".to_string())?
                                    .parse()
                                    .map_err(|_| "invalid width in (_ bvN W)".to_string())?;
                                return Ok(TermVal::Bv(Bv::from_decimal_str(dec, w)?));
                            }
                        }
                    }
                }

                // Special form: `(let ((v1 e1) (v2 e2) ...) body)`
                if items[0].sym() == Some("let") {
                    if items.len() != 3 {
                        return Err(LowerError::Parse("let expects 2 arguments".to_string()));
                    }
                    let bindings = items[1]
                        .as_list()
                        .ok_or_else(|| "let bindings must be a list".to_string())?;
                    let mut frame = HashMap::with_capacity(bindings.len());
                    for bind in bindings {
                        let pair = bind
                            .as_list()
                            .ok_or_else(|| "let binding must be (var expr)".to_string())?;
                        if pair.len() != 2 {
                            return Err(LowerError::Parse("let binding must have 2 items".to_string()));
                        }
                        let vname = pair[0]
                            .sym()
                            .ok_or_else(|| "let binding name must be symbol".to_string())?;
                        // Evaluate in outer scope per SMT-LIB2 parallel let semantics!
                        let val = self.lower_term(&pair[1])?;
                        frame.insert(vname.to_string(), val);
                    }
                    self.scopes.push(frame);
                    let res = self.lower_term(&items[2]);
                    self.scopes.pop();
                    return res;
                }

                // Indexed operator application: `((_ op p1 ...) arg1 ...)`
                if let Some(head_list) = items[0].as_list() {
                    if head_list.len() >= 3 && head_list[0].sym() == Some("_") {
                        let op = head_list[1]
                            .sym()
                            .ok_or_else(|| "indexed op name missing".to_string())?;
                        let mut params = Vec::with_capacity(head_list.len() - 2);
                        for p in &head_list[2..] {
                            let n: usize = p
                                .sym()
                                .ok_or_else(|| format!("non-numeral index in {op}"))?
                                .parse()
                                .map_err(|_| format!("invalid numeral index in {op}"))?;
                            params.push(n);
                        }
                        return self.lower_indexed_op(op, &params, &items[1..]);
                    }
                }

                let head = items[0]
                    .sym()
                    .ok_or_else(|| "compound operator head not supported".to_string())?;
                let args = &items[1..];

                // Parameterized macro call?
                if let Some(m) = self.macros.get(head).cloned() {
                    if m.params.len() != args.len() {
                        return Err(LowerError::Parse(format!(
                            "macro '{head}' expects {} args, got {}",
                            m.params.len(),
                            args.len()
                        )));
                    }
                    let mut frame = HashMap::with_capacity(m.params.len());
                    for (p, a) in m.params.into_iter().zip(args.iter()) {
                        frame.insert(p, self.lower_term(a)?);
                    }
                    self.scopes.push(frame);
                    let body_sexp = m.body.to_sexp();
                    let res = self.lower_term(&body_sexp);
                    self.scopes.pop();
                    return res;
                }

                // Uninterpreted function call (`QF_UFBV` / `QF_AUFBV`)?
                if let Some(uf) = self.ufs.get(head).cloned() {
                    if uf.arg_sorts.len() != args.len() {
                        return Err(LowerError::Parse(format!(
                            "UF '{head}' expects {} args, got {}",
                            uf.arg_sorts.len(),
                            args.len()
                        )));
                    }
                    let mut lowered_args = Vec::with_capacity(args.len());
                    for (a, expected_sort) in args.iter().zip(uf.arg_sorts.iter()) {
                        let val = self.lower_term(a)?;
                        match (&val, expected_sort) {
                            (TermVal::Bool(_), DeclSort::Bool) => {}
                            (TermVal::Bv(bv), DeclSort::BitVec(w)) if bv.width() == *w => {}
                            _ => {
                                return Err(LowerError::Parse(format!(
                                    "UF '{head}' argument sort mismatch"
                                )));
                            }
                        }
                        lowered_args.push(val);
                    }
                    return self.ackermann_apply((true, uf.id), lowered_args, uf.ret_sort);
                }

                self.lower_op(head, args)
            }
        }
    }

    pub(crate) fn apply_extract(&mut self, bv: &Bv, hi: usize, lo: usize) -> Result<TermVal, LowerError> {
        if hi < lo || hi >= bv.width() {
            return Err(LowerError::Parse(format!(
                "invalid extract params [{hi}, {lo}] for width {}",
                bv.width()
            )));
        }
        let out_bv = bv.extract(hi, lo);
        if self.enable_ring && bv.width() <= 256 {
            let mut src_meta = self.get_meta(bv);
            let src_id = match src_meta.src_id {
                Some(id) => id,
                None => {
                    let id = self.ring.register_source(
                        bv,
                        src_meta.poly.clone(),
                        src_meta.interval,
                    );
                    src_meta.src_id = Some(id);
                    self.record_meta(bv, src_meta.clone());
                    id
                }
            };
            let out_w = hi - lo + 1;
            let interval = src_meta
                .interval
                .map(|iv| {
                    let shifted = UInterval::lshr_const(iv, lo);
                    if hi + 1 == bv.width() || shifted.hi <= U256::mask(out_w) {
                        shifted
                    } else {
                        UInterval::full(out_w)
                    }
                })
                .map(|iv| iv.tighten_known_bits(&out_bv))
                .or_else(|| Some(UInterval::full(out_w).tighten_known_bits(&out_bv)));
            let fits_in_out = src_meta
                .interval
                .is_some_and(|iv| iv.hi <= U256::mask(out_w));
            let poly = if lo == 0 {
                src_meta
                    .poly
                    .as_ref()
                    .and_then(|p| self.ring.trunc_poly(p, out_w, fits_in_out))
            } else {
                src_meta
                    .poly
                    .as_ref()
                    .and_then(|p| p.shr_const_exact(lo))
                    .and_then(|sp| self.ring.trunc_poly(&sp, out_w, hi + 1 == bv.width()))
            }
            .or_else(|| Some(RingPoly::atom(out_w, self.ring.atom_for(&out_bv))));
            self.record_meta(
                &out_bv,
                BvMeta {
                    interval,
                    poly,
                    slice_of: Some((src_id, bv.width(), hi, lo)),
                    src_id: None,
                },
            );
        }
        Ok(TermVal::Bv(out_bv))
    }

    pub(crate) fn apply_zero_extend(&mut self, bv: &Bv, pad: usize) -> TermVal {
        let out_bv = bv.zero_ext(pad);
        if self.enable_ring && out_bv.width() <= 256 {
            let src_meta = self.get_meta(bv);
            let zmeta = self.ring.zext_meta(bv, &src_meta, pad);
            self.record_meta(&out_bv, zmeta);
        }
        TermVal::Bv(out_bv)
    }

    pub(crate) fn apply_sign_extend(&mut self, bv: &Bv, pad: usize) -> TermVal {
        let out_bv = bv.sign_ext(pad);
        if self.enable_ring && out_bv.width() <= 256 {
            let src_meta = self.get_meta(bv);
            let smeta = self.ring.sext_meta(bv, &src_meta, pad);
            self.record_meta(&out_bv, smeta);
        }
        TermVal::Bv(out_bv)
    }

    fn lower_indexed_op(
        &mut self,
        op: &str,
        params: &[usize],
        args: &[Sexp<'_>],
    ) -> Result<TermVal, LowerError> {
        if args.len() != 1 {
            return Err(LowerError::Parse(format!(
                "indexed op '{op}' expects 1 argument, got {}",
                args.len()
            )));
        }
        let val = self.lower_term(&args[0])?;
        let bv = val.as_bv()?;
        match op {
            "extract" => {
                if params.len() != 2 {
                    return Err(LowerError::Parse(format!(
                        "invalid extract params {params:?} for width {}",
                        bv.width()
                    )));
                }
                self.apply_extract(bv, params[0], params[1])
            }
            "zero_extend" => {
                if params.len() != 1 {
                    return Err(LowerError::Parse("zero_extend expects 1 param".to_string()));
                }
                Ok(self.apply_zero_extend(bv, params[0]))
            }
            "sign_extend" => {
                if params.len() != 1 {
                    return Err(LowerError::Parse("sign_extend expects 1 param".to_string()));
                }
                Ok(self.apply_sign_extend(bv, params[0]))
            }
            "repeat" => {
                if params.len() != 1 || params[0] == 0 {
                    return Err(LowerError::Parse("repeat expects 1 param >= 1".to_string()));
                }
                Ok(TermVal::Bv(bv.repeat(params[0])))
            }
            "rotate_left" => {
                if params.len() != 1 {
                    return Err(LowerError::Parse("rotate_left expects 1 param".to_string()));
                }
                Ok(TermVal::Bv(bv.rotate_left(params[0])))
            }
            "rotate_right" => {
                if params.len() != 1 {
                    return Err(LowerError::Parse("rotate_right expects 1 param".to_string()));
                }
                Ok(TermVal::Bv(bv.rotate_right(params[0])))
            }
            _ => Err(LowerError::Unsupported(UnsupportedTheory(format!(
                "unsupported indexed op '{op}'"
            )))),
        }
    }

    pub(crate) fn apply_bvnot(&mut self, ab: &Bv) -> TermVal {
        let w = ab.width();
        if self.enable_ring && w <= 256 {
            let ma = self.get_meta(ab);
            if let Some(p) = ma.poly.as_ref().and_then(|p| p.bit_not()) {
                if let Some(rep) = self.try_ring_canon(&p, None) {
                    return TermVal::Bv(rep);
                }
                let res = ab.bit_not();
                let iv = UInterval::full(w).tighten_known_bits(&res);
                self.record_meta(
                    &res,
                    BvMeta {
                        interval: Some(iv),
                        poly: Some(p),
                        slice_of: None,
                        src_id: None,
                    },
                );
                return TermVal::Bv(res);
            }
        }
        let res = ab.bit_not();
        if self.enable_ring && w <= 256 {
            let iv = UInterval::full(w).tighten_known_bits(&res);
            let poly = Some(RingPoly::atom(w, self.ring.atom_for(&res)));
            self.record_meta(
                &res,
                BvMeta {
                    interval: Some(iv),
                    poly,
                    slice_of: None,
                    src_id: None,
                },
            );
        }
        TermVal::Bv(res)
    }

    pub(crate) fn apply_bvneg(&mut self, ab: &Bv) -> TermVal {
        let w = ab.width();
        if self.enable_ring && w <= 256 {
            let ma = self.get_meta(ab);
            if let Some(p) = ma.poly.map(|p| p.neg()) {
                if let Some(rep) = self.try_ring_canon(&p, None) {
                    return TermVal::Bv(rep);
                }
                let res = self.solver.bv_neg(ab);
                let iv = UInterval::full(w).tighten_known_bits(&res);
                self.record_meta(
                    &res,
                    BvMeta {
                        interval: Some(iv),
                        poly: Some(p),
                        slice_of: None,
                        src_id: None,
                    },
                );
                return TermVal::Bv(res);
            }
        }
        let res = self.solver.bv_neg(ab);
        if self.enable_ring && w <= 256 {
            let iv = UInterval::full(w).tighten_known_bits(&res);
            let poly = Some(RingPoly::atom(w, self.ring.atom_for(&res)));
            self.record_meta(
                &res,
                BvMeta {
                    interval: Some(iv),
                    poly,
                    slice_of: None,
                    src_id: None,
                },
            );
        }
        TermVal::Bv(res)
    }

    pub(crate) fn apply_bvadd_step(&mut self, acc: &Bv, rb: &Bv) -> Result<Bv, LowerError> {
        if acc.width() != rb.width() {
            return Err(LowerError::Parse("BV operand width mismatch".to_string()));
        }
        let w = acc.width();
        let mut pre_meta: Option<(UInterval, bool, Option<RingPoly>)> = None;
        if self.enable_ring && w <= 256 {
            let ma = self.get_meta(acc);
            let mb = self.get_meta(rb);
            let (iv, no_ovf) = match (ma.interval, mb.interval) {
                (Some(ia), Some(ib)) => UInterval::add(ia, ib, w),
                _ => (UInterval::full(w), false),
            };
            let poly = match (ma.poly.as_ref(), mb.poly.as_ref()) {
                (Some(pa), Some(pb)) => pa.add(pb, no_ovf),
                _ => None,
            };
            if let Some(ref p) = poly {
                if let Some(rep) = self.try_ring_canon(p, Some(iv)) {
                    if no_ovf {
                        self.record_mul_add_prov(acc, rb, &rep);
                    }
                    return Ok(rep);
                }
            }
            pre_meta = Some((iv, no_ovf, poly));
        }
        let next = self.solver.bv_add_carry(acc, rb, Signal::FALSE).0;
        if let Some((iv, no_ovf, poly)) = pre_meta {
            if no_ovf {
                self.record_mul_add_prov(acc, rb, &next);
            }
            let poly = poly.or_else(|| Some(RingPoly::atom(w, self.ring.atom_for(&next))));
            self.record_meta(
                &next,
                BvMeta {
                    interval: Some(iv.tighten_known_bits(&next)),
                    poly,
                    slice_of: None,
                    src_id: None,
                },
            );
        }
        Ok(next)
    }

    pub(crate) fn apply_bvmul_step(&mut self, acc: &Bv, rb_raw: &Bv) -> Result<Bv, LowerError> {
        if acc.width() != rb_raw.width() {
            return Err(LowerError::Parse("BV operand width mismatch".to_string()));
        }
        let rb = if self.enable_word_cuts {
            self.try_canonicalize_word(rb_raw.clone(), 16, 128, 4_000)
        } else {
            rb_raw.clone()
        };
        let w = acc.width();

        // Exact quotient-remainder inverse shortcut (100% unconditional even for d == 0!):
        // `bvudiv(num, d) * d == num - bvurem(num, d)` and `bvsdiv(num, d) * d == num - bvsrem(num, d)`.
        let div_hit = self
            .div_mul_shortcuts
            .get(&(acc.bits.clone(), rb.bits.clone()))
            .or_else(|| self.div_mul_shortcuts.get(&(rb.bits.clone(), acc.bits.clone())))
            .cloned();
        if let Some((num_bv, rem_bv)) = div_hit {
            let next = self.solver.bv_sub_borrow(&num_bv, &rem_bv).0;
            if self.enable_ring && w <= 256 {
                let mn = self.get_meta(&num_bv);
                let mr = self.get_meta(&rem_bv);
                let poly = match (mn.poly.as_ref(), mr.poly.as_ref()) {
                    (Some(pn), Some(pr)) => pn.sub(pr, false),
                    _ => None,
                };
                let iv = mn
                    .interval
                    .map(|in_iv| UInterval { lo: U256::ZERO, hi: in_iv.hi })
                    .unwrap_or_else(|| UInterval::full(w))
                    .tighten_known_bits(&next);
                if let Some(ref p) = poly {
                    if let Some(rep) = self.try_ring_canon(p, Some(iv)) {
                        return Ok(rep);
                    }
                }
                let poly = poly.or_else(|| Some(RingPoly::atom(w, self.ring.atom_for(&next))));
                self.record_meta(
                    &next,
                    BvMeta {
                        interval: Some(iv),
                        poly,
                        slice_of: None,
                        src_id: None,
                    },
                );
            }
            return Ok(next);
        }

        // Compute RingPoly BEFORE Wallace bit-blasting so algebraically equivalent
        // products unify in O(1) without constructing a 64×64 multiplier!
        let mut pre_meta: Option<(UInterval, bool, Option<RingPoly>)> = None;
        if self.enable_ring && w <= 256 {
            let ma = self.get_meta(acc);
            let mb = self.get_meta(&rb);
            let (iv, no_ovf) = match (ma.interval, mb.interval) {
                (Some(ia), Some(ib)) => UInterval::mul(ia, ib, w),
                _ => (UInterval::full(w), false),
            };
            let poly = match (ma.poly.as_ref(), mb.poly.as_ref()) {
                (Some(pa), Some(pb)) => self.ring.mul_poly(pa, pb, no_ovf),
                _ => None,
            };
            if let Some(ref p) = poly {
                if let Some(rep) = self.try_ring_canon(p, Some(iv)) {
                    if no_ovf {
                        self.mul_provenance
                            .insert(rep.bits.clone(), (acc.clone(), rb.clone(), true));
                    }
                    return Ok(rep);
                }
            }
            pre_meta = Some((iv, no_ovf, poly));
        }

        let next = self.solver.bv_mul(acc, &rb);
        if let Some((iv, no_ovf, poly)) = pre_meta {
            if no_ovf {
                self.mul_provenance
                    .insert(next.bits.clone(), (acc.clone(), rb.clone(), true));
            }
            let poly = poly.or_else(|| Some(RingPoly::atom(w, self.ring.atom_for(&next))));
            self.record_meta(
                &next,
                BvMeta {
                    interval: Some(iv.tighten_known_bits(&next)),
                    poly,
                    slice_of: None,
                    src_id: None,
                },
            );
        }
        Ok(next)
    }

    pub(crate) fn apply_bvmul_first(&mut self, first: &Bv) -> Bv {
        if self.enable_word_cuts {
            self.try_canonicalize_word(first.clone(), 16, 128, 4_000)
        } else {
            first.clone()
        }
    }

    pub(crate) fn apply_bvsub_step(&mut self, acc: &Bv, rb: &Bv) -> Result<Bv, LowerError> {
        self.apply_bv_meta_step(
            acc,
            rb,
            |s, a, b| s.bv_sub_borrow(a, b).0,
            |ma, mb, w| {
                let (iv, no_ovf) = match (ma.interval, mb.interval) {
                    (Some(ia), Some(ib)) => UInterval::sub(ia, ib, w),
                    _ => (UInterval::full(w), false),
                };
                let poly = match (ma.poly.as_ref(), mb.poly.as_ref()) {
                    (Some(pa), Some(pb)) => pa.sub(pb, no_ovf),
                    _ => None,
                };
                BvMeta {
                    interval: Some(iv),
                    poly,
                    slice_of: None,
                    src_id: None,
                }
            },
        )
    }

    pub(crate) fn apply_bvand_step(&mut self, acc: &Bv, rb: &Bv) -> Result<Bv, LowerError> {
        self.apply_bv_meta_step(
            acc,
            rb,
            |s, a, b| s.bv_and(a, b),
            |ma, mb, w| {
                let iv = match (ma.interval, mb.interval) {
                    (Some(ia), Some(ib)) => UInterval::bitand(ia, ib),
                    _ => UInterval::full(w),
                };
                BvMeta {
                    interval: Some(iv),
                    poly: None,
                    slice_of: None,
                    src_id: None,
                }
            },
        )
    }

    pub(crate) fn apply_bvor_step(&mut self, acc: &Bv, rb: &Bv) -> Result<Bv, LowerError> {
        self.apply_bv_meta_step(
            acc,
            rb,
            |s, a, b| s.bv_or(a, b),
            |ma, mb, w| {
                let iv = match (ma.interval, mb.interval) {
                    (Some(ia), Some(ib)) => UInterval::bitor(ia, ib, w),
                    _ => UInterval::full(w),
                };
                BvMeta {
                    interval: Some(iv),
                    poly: None,
                    slice_of: None,
                    src_id: None,
                }
            },
        )
    }

    fn apply_bv_meta_step(
        &mut self,
        acc: &Bv,
        rb: &Bv,
        f: fn(&mut BvSolver, &Bv, &Bv) -> Bv,
        m_fn: fn(&BvMeta, &BvMeta, usize) -> BvMeta,
    ) -> Result<Bv, LowerError> {
        if acc.width() != rb.width() {
            return Err(LowerError::Parse("BV operand width mismatch".to_string()));
        }
        let w = acc.width();
        let mut pre_m: Option<BvMeta> = None;
        if self.enable_ring && w <= 256 {
            let ma = self.get_meta(acc);
            let mb = self.get_meta(rb);
            let m = m_fn(&ma, &mb, w);
            if let Some(ref p) = m.poly {
                if let Some(rep) = self.try_ring_canon(p, m.interval) {
                    return Ok(rep);
                }
            }
            pre_m = Some(m);
        }
        let next = f(&mut self.solver, acc, rb);
        if let Some(mut m) = pre_m {
            if next.bits == acc.bits {
                // Identity op (e.g. redundant `bvand` mask / `+ 0`) preserves exact RingPoly!
            } else if next.bits == rb.bits {
                let mb = self.get_meta(rb);
                self.record_meta(&next, mb);
            } else {
                m.interval = m
                    .interval
                    .map(|iv| iv.tighten_known_bits(&next))
                    .or_else(|| Some(UInterval::full(w).tighten_known_bits(&next)));
                if m.poly.is_none() {
                    let aid = self.ring.atom_for(&next);
                    m.poly = Some(RingPoly::atom(w, aid));
                }
                self.record_meta(&next, m);
            }
        }
        Ok(next)
    }

    pub(crate) fn apply_bvshl(&mut self, ab: &Bv, bb: &Bv) -> Result<TermVal, LowerError> {
        if ab.width() != bb.width() {
            return Err(LowerError::Parse("BV operand width mismatch".to_string()));
        }
        let w = ab.width();
        if self.enable_ring && w <= 256 {
            if let Some(sh) = bb.as_const() {
                let sh_usize = sh.min(w as u64) as usize;
                let ma = self.get_meta(ab);
                let (iv, no_ovf) = match ma.interval {
                    Some(ia) => UInterval::shl_const(ia, sh_usize, w),
                    None => (UInterval::full(w), false),
                };
                let poly = ma.poly.map(|p| p.shl_const(sh_usize, no_ovf));
                if let Some(ref p) = poly {
                    if let Some(rep) = self.try_ring_canon(p, Some(iv)) {
                        return Ok(TermVal::Bv(rep));
                    }
                }
                let res = self.solver.bv_shl_smt2(ab, bb);
                self.record_meta(
                    &res,
                    BvMeta {
                        interval: Some(iv.tighten_known_bits(&res)),
                        poly,
                        slice_of: None,
                        src_id: None,
                    },
                );
                return Ok(TermVal::Bv(res));
            }
        }
        Ok(TermVal::Bv(self.solver.bv_shl_smt2(ab, bb)))
    }

    pub(crate) fn apply_bvlshr(&mut self, ab: &Bv, bb: &Bv) -> Result<TermVal, LowerError> {
        if ab.width() != bb.width() {
            return Err(LowerError::Parse("BV operand width mismatch".to_string()));
        }
        let res = self.solver.bv_lshr_smt2(ab, bb);
        if self.enable_ring && res.width() <= 256 {
            if let Some(sh) = bb.as_const() {
                let sh_usize = sh.min(res.width() as u64) as usize;
                let ma = self.get_meta(ab);
                let iv = ma
                    .interval
                    .map(|ia| UInterval::lshr_const(ia, sh_usize))
                    .unwrap_or_else(|| UInterval::full(res.width()))
                    .tighten_known_bits(&res);
                let poly = ma
                    .poly
                    .as_ref()
                    .and_then(|p| p.shr_const_exact(sh_usize))
                    .or_else(|| Some(RingPoly::atom(res.width(), self.ring.atom_for(&res))));
                self.record_meta(
                    &res,
                    BvMeta {
                        interval: Some(iv),
                        poly,
                        slice_of: None,
                        src_id: None,
                    },
                );
            }
        }
        Ok(TermVal::Bv(res))
    }

    pub(crate) fn apply_bvashr(&mut self, ab: &Bv, bb: &Bv) -> Result<TermVal, LowerError> {
        if ab.width() != bb.width() {
            return Err(LowerError::Parse("BV operand width mismatch".to_string()));
        }
        let w = ab.width();
        let res = self.solver.bv_ashr_smt2(ab, bb);
        if self.enable_ring && w <= 256 {
            if let Some(sh) = bb.as_const() {
                let sh_usize = sh.min(w as u64) as usize;
                let ma = self.get_meta(ab);
                let known_nonneg = ab.bits[w - 1] == Signal::FALSE
                    || (w > 1 && ma.interval.is_some_and(|ia| ia.hi <= U256::mask(w - 1)));
                if known_nonneg {
                    let iv = ma
                        .interval
                        .map(|ia| UInterval::lshr_const(ia, sh_usize))
                        .unwrap_or_else(|| UInterval::full(w))
                        .tighten_known_bits(&res);
                    let poly = ma
                        .poly
                        .as_ref()
                        .and_then(|p| p.shr_const_exact(sh_usize))
                        .or_else(|| Some(RingPoly::atom(w, self.ring.atom_for(&res))));
                    self.record_meta(
                        &res,
                        BvMeta {
                            interval: Some(iv),
                            poly,
                            slice_of: None,
                            src_id: None,
                        },
                    );
                } else if sh_usize > 0 && sh_usize < w {
                    let lo_part = Bv {
                        bits: res.bits[..(w - sh_usize)].to_vec(),
                    };
                    let lo_meta = self.get_meta(&lo_part);
                    let smeta = self.ring.sext_meta(&lo_part, &lo_meta, sh_usize);
                    self.record_meta(&res, smeta);
                }
            }
        }
        Ok(TermVal::Bv(res))
    }

    pub(crate) fn apply_concat_step(&mut self, acc: &Bv, rb: &Bv) -> Bv {
        let next = Bv::concat(acc, rb);
        if self.enable_ring && next.width() <= 256 {
            let ma = self.get_meta(acc);
            let mb = self.get_meta(rb);
            let cm = self.ring.concat_meta(acc, &ma, rb, &mb, &next);
            self.record_meta(&next, cm);
        }
        next
    }

    pub(crate) fn apply_udiv_or_urem(
        &mut self,
        a: &Bv,
        b: &Bv,
        want_quot: bool,
    ) -> Result<TermVal, LowerError> {
        if a.width() != b.width() {
            return Err(LowerError::Parse("BV operand width mismatch".to_string()));
        }
        let w = a.width();

        // Exact self-division shortcut: `a / a == ite(a == 0, all_ones, 1)`, `a % a == 0`.
        if a.bits == b.bits {
            if !want_quot {
                return Ok(TermVal::Bv(Bv::zero(w)));
            }
            let zero = Bv::zero(w);
            let is_z = self.solver.bv_eq(b, &zero);
            let all_ones = Bv::all_ones(w);
            let mut one_bits = vec![Signal::FALSE; w];
            one_bits[0] = Signal::TRUE;
            let one = Bv { bits: one_bits };
            return Ok(TermVal::Bv(self.solver.bv_ite(is_z, &all_ones, &one)));
        }

        // Exact unsigned interval & Euclidean quotient-remainder shortcuts (100% sound!).
        if self.enable_ring && w <= 256 {
            let ma = self.get_meta(a);
            let mb = self.get_meta(b);
            if let (Some(ia), Some(ib)) = (ma.interval, mb.interval) {
                if UInterval::provably_ult(ia, ib) == Some(true) {
                    // `0 <= a < b` implies `b > 0`, `a / b == 0`, `a % b == a`!
                    return Ok(TermVal::Bv(if want_quot {
                        Bv::zero(w)
                    } else {
                        a.clone()
                    }));
                }
                if !ib.lo.is_zero() {
                    // `b >= 1` is guaranteed!
                    if let Some((q0, d0, true)) = self.mul_provenance.get(&a.bits).cloned() {
                        if d0.bits == b.bits {
                            return Ok(TermVal::Bv(if want_quot { q0 } else { Bv::zero(w) }));
                        }
                        if q0.bits == b.bits {
                            return Ok(TermVal::Bv(if want_quot { d0 } else { Bv::zero(w) }));
                        }
                    }
                    if let Some((q0, d0, r0, true)) = self.mul_add_provenance.get(&a.bits).cloned()
                    {
                        let mr = self.get_meta(&r0);
                        if let Some(ir) = mr.interval {
                            if UInterval::provably_ult(ir, ib) == Some(true) {
                                if d0.bits == b.bits {
                                    return Ok(TermVal::Bv(if want_quot { q0 } else { r0 }));
                                }
                                if q0.bits == b.bits {
                                    return Ok(TermVal::Bv(if want_quot { d0 } else { r0 }));
                                }
                            }
                        }
                    }
                }
            }
        }

        let key = (a.bits.clone(), b.bits.clone());
        let (q, r) = if let Some(cached) = self.udiv_cache.get(&key) {
            cached.clone()
        } else {
            let (q, r) = self.solver.bv_udiv_urem(a, b);
            self.udiv_cache.insert(key, (q.clone(), r.clone()));
            self.div_mul_shortcuts
                .insert((q.bits.clone(), b.bits.clone()), (a.clone(), r.clone()));
            if self.enable_ring && w <= 256 {
                let ma = self.get_meta(a);
                let mb = self.get_meta(b);
                if let (Some(ia), Some(ib)) = (ma.interval, mb.interval) {
                    let iq = UInterval::udiv(ia, ib, w).tighten_known_bits(&q);
                    let ir = UInterval::urem(ia, ib, w).tighten_known_bits(&r);
                    let pq = Some(RingPoly::atom(w, self.ring.atom_for(&q)));
                    let pr = Some(RingPoly::atom(w, self.ring.atom_for(&r)));
                    self.record_meta(
                        &q,
                        BvMeta {
                            interval: Some(iq),
                            poly: pq,
                            slice_of: None,
                            src_id: None,
                        },
                    );
                    self.record_meta(
                        &r,
                        BvMeta {
                            interval: Some(ir),
                            poly: pr,
                            slice_of: None,
                            src_id: None,
                        },
                    );
                }
            }
            (q, r)
        };
        Ok(TermVal::Bv(if want_quot { q } else { r }))
    }

    pub(crate) fn apply_sdiv_or_srem(
        &mut self,
        a: &Bv,
        b: &Bv,
        want_quot: bool,
    ) -> Result<TermVal, LowerError> {
        if a.width() != b.width() {
            return Err(LowerError::Parse("BV operand width mismatch".to_string()));
        }
        let key = (a.bits.clone(), b.bits.clone());
        let (q, r) = if let Some(cached) = self.sdiv_cache.get(&key) {
            cached.clone()
        } else {
            let (q, r) = self.solver.bv_sdiv_srem(a, b);
            self.sdiv_cache.insert(key, (q.clone(), r.clone()));
            self.div_mul_shortcuts
                .insert((q.bits.clone(), b.bits.clone()), (a.clone(), r.clone()));
            (q, r)
        };
        Ok(TermVal::Bv(if want_quot { q } else { r }))
    }

    pub(crate) fn apply_cmp_unsigned(
        &mut self,
        ab: &Bv,
        bb: &Bv,
        kind: UnsignedCmp,
    ) -> Result<TermVal, LowerError> {
        if ab.width() != bb.width() {
            return Err(LowerError::Parse("BV comparison width mismatch".to_string()));
        }
        if self.enable_ring && !self.bypass_interval_cmp && ab.width() <= 256 {
            let ma = self.get_meta(ab);
            let mb = self.get_meta(bb);
            if let (Some(ia), Some(ib)) = (ma.interval, mb.interval) {
                let decided = match kind {
                    UnsignedCmp::Ult => UInterval::provably_ult(ia, ib),
                    UnsignedCmp::Ule => UInterval::provably_ule(ia, ib),
                    UnsignedCmp::Ugt => UInterval::provably_ult(ib, ia),
                    UnsignedCmp::Uge => UInterval::provably_ule(ib, ia),
                };
                if let Some(val) = decided {
                    return Ok(TermVal::Bool(Signal::from_bool(val)));
                }
            }
            // Exact overflow-free polynomial dominance (discharges `bvult(base + len, base)` in O(1)!):
            if let (Some(pa), Some(pb)) = (ma.poly.as_ref(), mb.poly.as_ref()) {
                let decided = match kind {
                    UnsignedCmp::Ult => {
                        if pa.provably_uge(pb) {
                            Some(false)
                        } else if pb.provably_ugt(pa) {
                            Some(true)
                        } else {
                            None
                        }
                    }
                    UnsignedCmp::Ule => {
                        if pb.provably_uge(pa) {
                            Some(true)
                        } else if pa.provably_ugt(pb) {
                            Some(false)
                        } else {
                            None
                        }
                    }
                    UnsignedCmp::Ugt => {
                        if pb.provably_uge(pa) {
                            Some(false)
                        } else if pa.provably_ugt(pb) {
                            Some(true)
                        } else {
                            None
                        }
                    }
                    UnsignedCmp::Uge => {
                        if pa.provably_uge(pb) {
                            Some(true)
                        } else if pb.provably_ugt(pa) {
                            Some(false)
                        } else {
                            None
                        }
                    }
                };
                if let Some(val) = decided {
                    return Ok(TermVal::Bool(Signal::from_bool(val)));
                }
            }
        }
        let sig = match kind {
            UnsignedCmp::Ult => self.solver.bv_ult(ab, bb),
            UnsignedCmp::Ule => self.solver.bv_ule(ab, bb),
            UnsignedCmp::Ugt => self.solver.bv_ugt(ab, bb),
            UnsignedCmp::Uge => self.solver.bv_uge(ab, bb),
        };
        Ok(TermVal::Bool(sig))
    }

    pub(crate) fn apply_store(
        &mut self,
        arr: ArrayVal,
        idx: Bv,
        val: TermVal,
    ) -> Result<TermVal, LowerError> {
        if idx.width() != arr.key_width() {
            return Err(LowerError::Parse(format!(
                "store index width mismatch: expected {}, got {}",
                arr.key_width(),
                idx.width()
            )));
        }
        let (val_is_bool, val_w) = arr.val_spec();
        match (&val, val_is_bool) {
            (TermVal::Bool(_), true) => {}
            (TermVal::Bv(bv), false) if bv.width() == val_w => {}
            _ => {
                return Err(LowerError::Parse(
                    "store value sort/width mismatch".to_string(),
                ));
            }
        }
        Ok(TermVal::Array(ArrayVal::Store {
            prev: Box::new(arr),
            idx,
            val: Box::new(val),
        }))
    }

    pub(crate) fn apply_select(
        &mut self,
        arr: &ArrayVal,
        idx: &Bv,
    ) -> Result<TermVal, LowerError> {
        if idx.width() != arr.key_width() {
            return Err(LowerError::Parse(format!(
                "select index width mismatch: expected {}, got {}",
                arr.key_width(),
                idx.width()
            )));
        }
        let mut steps = 0usize;
        self.eval_select(arr, idx, &mut steps)
    }

    fn lower_op(&mut self, op: &str, args: &[Sexp<'_>]) -> Result<TermVal, LowerError> {
        match op {
            // --- Boolean operators ---
            "not" => {
                if args.len() != 1 {
                    return Err(LowerError::Parse("not expects 1 arg".to_string()));
                }
                Ok(TermVal::Bool(self.lower_term(&args[0])?.as_bool()?.inv()))
            }
            "and" => {
                let mut acc = Signal::TRUE;
                for a in args {
                    let s = self.lower_term(a)?.as_bool()?;
                    acc = self.solver.circuit.and(acc, s);
                }
                Ok(TermVal::Bool(acc))
            }
            "or" => {
                let mut acc = Signal::FALSE;
                for a in args {
                    let s = self.lower_term(a)?.as_bool()?;
                    acc = self.solver.circuit.or(acc, s);
                }
                Ok(TermVal::Bool(acc))
            }
            "xor" => {
                let mut acc = Signal::FALSE;
                for a in args {
                    let s = self.lower_term(a)?.as_bool()?;
                    acc = self.solver.circuit.xor(acc, s);
                }
                Ok(TermVal::Bool(acc))
            }
            "=>" => {
                if args.len() < 2 {
                    return Err(LowerError::Parse("=> expects >= 2 args".to_string()));
                }
                // Right-associative: (=> a b c) == (!a | (!b | c))
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.lower_term(a)?.as_bool()?);
                }
                let mut acc = *vals.last().unwrap();
                for &v in vals[..vals.len() - 1].iter().rev() {
                    acc = self.solver.circuit.or(v.inv(), acc);
                }
                Ok(TermVal::Bool(acc))
            }
            "=" => {
                if args.len() < 2 {
                    return Err(LowerError::Parse("= expects >= 2 args".to_string()));
                }
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.lower_term(a)?);
                }
                let mut acc = Signal::TRUE;
                for pair in vals.windows(2) {
                    let eq = self.terms_eq(&pair[0], &pair[1])?;
                    acc = self.solver.circuit.and(acc, eq);
                }
                Ok(TermVal::Bool(acc))
            }
            "distinct" => {
                if args.len() < 2 {
                    return Err(LowerError::Parse("distinct expects >= 2 args".to_string()));
                }
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.lower_term(a)?);
                }
                let mut acc = Signal::TRUE;
                for i in 0..vals.len() {
                    for j in (i + 1)..vals.len() {
                        let ne = self.terms_eq(&vals[i], &vals[j])?.inv();
                        acc = self.solver.circuit.and(acc, ne);
                    }
                }
                Ok(TermVal::Bool(acc))
            }
            "ite" => {
                if args.len() != 3 {
                    return Err(LowerError::Parse("ite expects 3 args".to_string()));
                }
                let c = self.lower_term(&args[0])?.as_bool()?;
                let t = self.lower_term(&args[1])?;
                let e = self.lower_term(&args[2])?;
                self.ite_term_val(c, &t, &e)
            }

            // --- Unary BV operators ---
            "bvnot" => {
                if args.len() != 1 {
                    return Err(LowerError::Parse("bvnot expects 1 arg".to_string()));
                }
                let a = self.lower_term(&args[0])?;
                Ok(self.apply_bvnot(a.as_bv()?))
            }
            "bvneg" => {
                if args.len() != 1 {
                    return Err(LowerError::Parse("bvneg expects 1 arg".to_string()));
                }
                let a = self.lower_term(&args[0])?;
                Ok(self.apply_bvneg(a.as_bv()?))
            }
            "bvredor" => {
                if args.len() != 1 {
                    return Err(LowerError::Parse("bvredor expects 1 arg".to_string()));
                }
                let a = self.lower_term(&args[0])?;
                Ok(TermVal::Bv(self.solver.bv_redor(a.as_bv()?)))
            }
            "bvredand" => {
                if args.len() != 1 {
                    return Err(LowerError::Parse("bvredand expects 1 arg".to_string()));
                }
                let a = self.lower_term(&args[0])?;
                Ok(TermVal::Bv(self.solver.bv_redand(a.as_bv()?)))
            }

            // --- Associative / Binary BV operators with Ring + Interval tracking ---
            "bvadd" => self.lower_bvadd(args),
            "bvsub" => {
                if args.len() < 2 {
                    return Err(LowerError::Parse("BV op expects >= 2 args".to_string()));
                }
                let mut acc = self.lower_term(&args[0])?.as_bv()?.clone();
                for a in &args[1..] {
                    let rhs = self.lower_term(a)?;
                    acc = self.apply_bvsub_step(&acc, rhs.as_bv()?)?;
                }
                Ok(TermVal::Bv(acc))
            }
            "bvmul" => {
                if args.len() < 2 {
                    return Err(LowerError::Parse("bvmul expects >= 2 args".to_string()));
                }
                let first = self.lower_term(&args[0])?.as_bv()?.clone();
                let mut acc = self.apply_bvmul_first(&first);
                for a in &args[1..] {
                    let rhs = self.lower_term(a)?;
                    acc = self.apply_bvmul_step(&acc, rhs.as_bv()?)?;
                }
                Ok(TermVal::Bv(acc))
            }
            "bvand" => {
                if args.len() < 2 {
                    return Err(LowerError::Parse("BV op expects >= 2 args".to_string()));
                }
                let mut acc = self.lower_term(&args[0])?.as_bv()?.clone();
                for a in &args[1..] {
                    let rhs = self.lower_term(a)?;
                    acc = self.apply_bvand_step(&acc, rhs.as_bv()?)?;
                }
                Ok(TermVal::Bv(acc))
            }
            "bvor" => {
                if args.len() < 2 {
                    return Err(LowerError::Parse("BV op expects >= 2 args".to_string()));
                }
                let mut acc = self.lower_term(&args[0])?.as_bv()?.clone();
                for a in &args[1..] {
                    let rhs = self.lower_term(a)?;
                    acc = self.apply_bvor_step(&acc, rhs.as_bv()?)?;
                }
                Ok(TermVal::Bv(acc))
            }
            "bvxor" => self.fold_bv(args, |s, a, b| s.bv_xor(a, b)),
            "bvnand" => self.bin_bv(args, |s, a, b| s.bv_and(a, b).bit_not()),
            "bvnor" => self.bin_bv(args, |s, a, b| s.bv_or(a, b).bit_not()),
            "bvxnor" => self.bin_bv(args, |s, a, b| s.bv_xor(a, b).bit_not()),
            "bvudiv" => self.lower_udiv_or_urem(args, true),
            "bvurem" => self.lower_udiv_or_urem(args, false),
            "bvsdiv" => self.lower_sdiv_or_srem(args, true),
            "bvsrem" => self.lower_sdiv_or_srem(args, false),
            "bvsmod" => self.bin_bv(args, |s, a, b| s.bv_smod(a, b)),
            // Strict SMT-LIB2 shift semantics (`shift >= width => 0 / sign-fill`)!
            "bvshl" => {
                if args.len() != 2 {
                    return Err(LowerError::Parse("bvshl expects 2 args".to_string()));
                }
                let a = self.lower_term(&args[0])?;
                let b = self.lower_term(&args[1])?;
                self.apply_bvshl(a.as_bv()?, b.as_bv()?)
            }
            "bvlshr" => {
                if args.len() != 2 {
                    return Err(LowerError::Parse("bvlshr expects 2 args".to_string()));
                }
                let a = self.lower_term(&args[0])?;
                let b = self.lower_term(&args[1])?;
                self.apply_bvlshr(a.as_bv()?, b.as_bv()?)
            }
            "bvashr" => {
                if args.len() != 2 {
                    return Err(LowerError::Parse("bvashr expects 2 args".to_string()));
                }
                let a = self.lower_term(&args[0])?;
                let b = self.lower_term(&args[1])?;
                self.apply_bvashr(a.as_bv()?, b.as_bv()?)
            }
            "ext_rotate_left" => self.bin_bv(args, |s, a, b| s.bv_ext_rotate_left(a, b)),
            "ext_rotate_right" => self.bin_bv(args, |s, a, b| s.bv_ext_rotate_right(a, b)),

            "bvcomp" => {
                if args.len() != 2 {
                    return Err(LowerError::Parse("bvcomp expects 2 args".to_string()));
                }
                let a = self.lower_term(&args[0])?;
                let b = self.lower_term(&args[1])?;
                let eq = self.terms_eq(&a, &b)?;
                Ok(TermVal::Bv(Bv { bits: vec![eq] }))
            }
            "concat" => {
                if args.len() < 2 {
                    return Err(LowerError::Parse("concat expects >= 2 args".to_string()));
                }
                let mut acc = self.lower_term(&args[0])?.as_bv()?.clone();
                for a in &args[1..] {
                    let rhs = self.lower_term(a)?;
                    acc = self.apply_concat_step(&acc, rhs.as_bv()?);
                }
                Ok(TermVal::Bv(acc))
            }

            // --- BV Comparisons (with Family-5 unsigned interval & overflow-free ring shortcuts!) ---
            "bvult" => self.cmp_bv_unsigned(args, UnsignedCmp::Ult),
            "bvule" => self.cmp_bv_unsigned(args, UnsignedCmp::Ule),
            "bvugt" => self.cmp_bv_unsigned(args, UnsignedCmp::Ugt),
            "bvuge" => self.cmp_bv_unsigned(args, UnsignedCmp::Uge),
            "bvslt" => self.cmp_bv(args, |s, a, b| s.bv_slt(a, b)),
            "bvsle" => self.cmp_bv(args, |s, a, b| s.bv_sle(a, b)),
            "bvsgt" => self.cmp_bv(args, |s, a, b| s.bv_sgt(a, b)),
            "bvsge" => self.cmp_bv(args, |s, a, b| s.bv_sge(a, b)),

            // --- Bounded QF_ABV Array Read-over-Write + Lazy Ackermannization ---
            "store" => self.lower_store(args),
            "select" => self.lower_select(args),
            other => Err(LowerError::Unsupported(UnsupportedTheory(format!(
                "unsupported SMT-LIB2 operator '{other}'"
            )))),
        }
    }

    pub(crate) fn ite_term_val(&mut self, c: Signal, t: &TermVal, e: &TermVal) -> Result<TermVal, LowerError> {
        match (t, e) {
            (TermVal::Bool(tb), TermVal::Bool(eb)) => {
                Ok(TermVal::Bool(self.solver.circuit.ite(c, *tb, *eb)))
            }
            (TermVal::Bv(tb), TermVal::Bv(eb)) => {
                if tb.width() != eb.width() {
                    return Err(LowerError::Parse("ite branch width mismatch".to_string()));
                }
                if c == Signal::TRUE || tb.bits == eb.bits {
                    return Ok(TermVal::Bv(tb.clone()));
                }
                if c == Signal::FALSE {
                    return Ok(TermVal::Bv(eb.clone()));
                }
                if self.enable_ring && tb.width() <= 256 {
                    let mt = self.get_meta(tb);
                    let me = self.get_meta(eb);
                    // Algebraic collapse: if both branches have the identical mod-2^w RingPoly,
                    // `ite(c, tb, eb) == tb` with 0 mux gates!
                    if let (Some(pt), Some(pe)) = (mt.poly.as_ref(), me.poly.as_ref()) {
                        if pt.diff_const(pe) == Some(U256::ZERO) {
                            return Ok(TermVal::Bv(tb.clone()));
                        }
                    }
                    let poly_opt = match (mt.poly.as_ref(), me.poly.as_ref()) {
                        (Some(pt), Some(pe)) => self.ring.ite_poly(c, pt, pe),
                        _ => None,
                    };
                    let joined_iv = match (mt.interval, me.interval) {
                        (Some(it), Some(ie)) => Some(UInterval::join(it, ie)),
                        _ => Some(UInterval::full(tb.width())),
                    };
                    if let Some(ref p) = poly_opt {
                        if let Some(rep) = self.try_ring_canon(p, joined_iv) {
                            return Ok(TermVal::Bv(rep));
                        }
                    }
                    let res = self.solver.bv_ite(c, tb, eb);
                    let interval = joined_iv.map(|iv| iv.tighten_known_bits(&res));
                    let poly = poly_opt
                        .or_else(|| Some(RingPoly::atom(res.width(), self.ring.atom_for(&res))));
                    self.record_meta(
                        &res,
                        BvMeta {
                            interval,
                            poly,
                            slice_of: None,
                            src_id: None,
                        },
                    );
                    return Ok(TermVal::Bv(res));
                }
                Ok(TermVal::Bv(self.solver.bv_ite(c, tb, eb)))
            }
            (TermVal::Array(ta), TermVal::Array(ea)) => {
                if ta.key_width() != ea.key_width() || ta.val_spec() != ea.val_spec() {
                    return Err(LowerError::Parse("ite array sort mismatch".to_string()));
                }
                if c == Signal::TRUE {
                    return Ok(TermVal::Array(ta.clone()));
                }
                if c == Signal::FALSE {
                    return Ok(TermVal::Array(ea.clone()));
                }
                Ok(TermVal::Array(ArrayVal::Ite {
                    cond: c,
                    then_arr: Box::new(ta.clone()),
                    else_arr: Box::new(ea.clone()),
                }))
            }
            _ => Err(LowerError::Parse("ite branch sort mismatch".to_string())),
        }
    }

    fn lower_store(&mut self, args: &[Sexp<'_>]) -> Result<TermVal, LowerError> {
        if args.len() != 3 {
            return Err(LowerError::Parse("store expects 3 args".to_string()));
        }
        let arr = self.lower_term(&args[0])?.as_array()?.clone();
        let idx = self.lower_term(&args[1])?.as_bv()?.clone();
        let val = self.lower_term(&args[2])?;
        self.apply_store(arr, idx, val)
    }

    fn lower_select(&mut self, args: &[Sexp<'_>]) -> Result<TermVal, LowerError> {
        if args.len() != 2 {
            return Err(LowerError::Parse("select expects 2 args".to_string()));
        }
        let arr = self.lower_term(&args[0])?.as_array()?.clone();
        let idx = self.lower_term(&args[1])?.as_bv()?.clone();
        self.apply_select(&arr, &idx)
    }

    fn eval_select(
        &mut self,
        arr: &ArrayVal,
        read_idx: &Bv,
        steps: &mut usize,
    ) -> Result<TermVal, LowerError> {
        *steps += 1;
        if *steps > 4096 {
            return Err(LowerError::Unsupported(UnsupportedTheory(
                "bounded QF_ABV select expansion depth limit exceeded".to_string(),
            )));
        }
        match arr {
            ArrayVal::Base {
                id,
                val_is_bool,
                val_w,
                ..
            } => {
                let ret_sort = if *val_is_bool {
                    DeclSort::Bool
                } else {
                    DeclSort::BitVec(*val_w)
                };
                self.ackermann_apply((false, *id), vec![TermVal::Bv(read_idx.clone())], ret_sort)
            }
            ArrayVal::Store { prev, idx, val } => {
                // Read-over-write with RingPoly::diff_const + interval non-aliasing shortcut!
                let eq = self.terms_eq(&TermVal::Bv(idx.clone()), &TermVal::Bv(read_idx.clone()))?;
                if eq == Signal::TRUE {
                    return Ok((**val).clone());
                }
                if eq == Signal::FALSE {
                    return self.eval_select(prev, read_idx, steps);
                }
                let else_val = self.eval_select(prev, read_idx, steps)?;
                self.ite_term_val(eq, val, &else_val)
            }
            ArrayVal::Ite {
                cond,
                then_arr,
                else_arr,
            } => {
                if *cond == Signal::TRUE {
                    return self.eval_select(then_arr, read_idx, steps);
                }
                if *cond == Signal::FALSE {
                    return self.eval_select(else_arr, read_idx, steps);
                }
                let t = self.eval_select(then_arr, read_idx, steps)?;
                let e = self.eval_select(else_arr, read_idx, steps)?;
                self.ite_term_val(*cond, &t, &e)
            }
        }
    }

    pub(crate) fn terms_eq(&mut self, a: &TermVal, b: &TermVal) -> Result<Signal, LowerError> {
        match (a, b) {
            (TermVal::Bool(sa), TermVal::Bool(sb)) => Ok(self.solver.circuit.iff(*sa, *sb)),
            (TermVal::Bv(ba), TermVal::Bv(bb)) => {
                if ba.width() != bb.width() {
                    return Err(LowerError::Parse(format!(
                        "equality width mismatch: {} vs {}",
                        ba.width(),
                        bb.width()
                    )));
                }
                if ba.bits == bb.bits {
                    return Ok(Signal::TRUE);
                }
                if self.enable_ring && ba.width() <= 256 {
                    let ma = self.get_meta(ba);
                    let mb = self.get_meta(bb);
                    // Exact mod-2^w ring polynomial identity / non-equality shortcut!
                    if let (Some(pa), Some(pb)) = (ma.poly.as_ref(), mb.poly.as_ref()) {
                        if let Some(diff) = pa.diff_const(pb) {
                            return Ok(Signal::from_bool(diff.is_zero()));
                        }
                    }
                    if !self.bypass_interval_cmp {
                        if let (Some(ia), Some(ib)) = (ma.interval, mb.interval) {
                            if let Some(eq) = UInterval::provably_eq(ia, ib) {
                                return Ok(Signal::from_bool(eq));
                            }
                        }
                    }
                }
                Ok(self.solver.bv_eq(ba, bb))
            }
            (TermVal::Array(aa), TermVal::Array(ab)) => {
                if let (ArrayVal::Base { id: id1, .. }, ArrayVal::Base { id: id2, .. }) = (aa, ab) {
                    if id1 == id2 {
                        return Ok(Signal::TRUE);
                    }
                }
                Err(LowerError::Unsupported(UnsupportedTheory(
                    "array extensionality (= mem1 mem2) not supported in bounded QF_ABV engine"
                        .to_string(),
                )))
            }
            _ => Err(LowerError::Parse("equality sort mismatch".to_string())),
        }
    }

    fn lower_bvadd(&mut self, args: &[Sexp<'_>]) -> Result<TermVal, LowerError> {
        if args.len() < 2 {
            return Err(LowerError::Parse("bvadd expects >= 2 args".to_string()));
        }
        let mut acc = self.lower_term(&args[0])?.as_bv()?.clone();
        for a in &args[1..] {
            let rhs = self.lower_term(a)?;
            acc = self.apply_bvadd_step(&acc, rhs.as_bv()?)?;
        }
        Ok(TermVal::Bv(acc))
    }

    fn record_mul_add_prov(&mut self, a: &Bv, b: &Bv, sum: &Bv) {
        if let Some((q, d, true)) = self.mul_provenance.get(&a.bits).cloned() {
            self.mul_add_provenance
                .insert(sum.bits.clone(), (q, d, b.clone(), true));
        } else if let Some((q, d, true)) = self.mul_provenance.get(&b.bits).cloned() {
            self.mul_add_provenance
                .insert(sum.bits.clone(), (q, d, a.clone(), true));
        }
    }

    fn lower_udiv_or_urem(
        &mut self,
        args: &[Sexp<'_>],
        want_quot: bool,
    ) -> Result<TermVal, LowerError> {
        if args.len() != 2 {
            return Err(LowerError::Parse("binary BV op expects 2 args".to_string()));
        }
        let a = self.lower_term(&args[0])?.as_bv()?.clone();
        let b = self.lower_term(&args[1])?.as_bv()?.clone();
        self.apply_udiv_or_urem(&a, &b, want_quot)
    }

    fn lower_sdiv_or_srem(
        &mut self,
        args: &[Sexp<'_>],
        want_quot: bool,
    ) -> Result<TermVal, LowerError> {
        if args.len() != 2 {
            return Err(LowerError::Parse("binary BV op expects 2 args".to_string()));
        }
        let a = self.lower_term(&args[0])?.as_bv()?.clone();
        let b = self.lower_term(&args[1])?.as_bv()?.clone();
        self.apply_sdiv_or_srem(&a, &b, want_quot)
    }

    fn cmp_bv_unsigned(&mut self, args: &[Sexp<'_>], kind: UnsignedCmp) -> Result<TermVal, LowerError> {
        if args.len() != 2 {
            return Err(LowerError::Parse("BV comparison expects 2 args".to_string()));
        }
        let a = self.lower_term(&args[0])?;
        let b = self.lower_term(&args[1])?;
        self.apply_cmp_unsigned(a.as_bv()?, b.as_bv()?, kind)
    }

    fn fold_bv(
        &mut self,
        args: &[Sexp<'_>],
        f: fn(&mut BvSolver, &Bv, &Bv) -> Bv,
    ) -> Result<TermVal, LowerError> {
        if args.len() < 2 {
            return Err(LowerError::Parse("BV op expects >= 2 args".to_string()));
        }
        let mut acc = self.lower_term(&args[0])?.as_bv()?.clone();
        for a in &args[1..] {
            let rhs = self.lower_term(a)?;
            let rb = rhs.as_bv()?;
            if acc.width() != rb.width() {
                return Err(LowerError::Parse("BV operand width mismatch".to_string()));
            }
            acc = f(&mut self.solver, &acc, rb);
        }
        Ok(TermVal::Bv(acc))
    }

    fn bin_bv(
        &mut self,
        args: &[Sexp<'_>],
        f: fn(&mut BvSolver, &Bv, &Bv) -> Bv,
    ) -> Result<TermVal, LowerError> {
        if args.len() != 2 {
            return Err(LowerError::Parse("binary BV op expects 2 args".to_string()));
        }
        let a = self.lower_term(&args[0])?;
        let b = self.lower_term(&args[1])?;
        let ab = a.as_bv()?;
        let bb = b.as_bv()?;
        if ab.width() != bb.width() {
            return Err(LowerError::Parse("BV operand width mismatch".to_string()));
        }
        Ok(TermVal::Bv(f(&mut self.solver, ab, bb)))
    }

    fn cmp_bv(
        &mut self,
        args: &[Sexp<'_>],
        f: fn(&mut BvSolver, &Bv, &Bv) -> Signal,
    ) -> Result<TermVal, LowerError> {
        if args.len() != 2 {
            return Err(LowerError::Parse("BV comparison expects 2 args".to_string()));
        }
        let a = self.lower_term(&args[0])?;
        let b = self.lower_term(&args[1])?;
        let ab = a.as_bv()?;
        let bb = b.as_bv()?;
        if ab.width() != bb.width() {
            return Err(LowerError::Parse("BV comparison width mismatch".to_string()));
        }
        Ok(TermVal::Bool(f(&mut self.solver, ab, bb)))
    }

    fn eval_signal_from_inputs(&self, sig: Signal, input_model: &[bool]) -> bool {
        if let Some(b) = sig.const_bool() {
            return b;
        }
        match self.solver.circuit.gate(sig.node()) {
            Gate::Input(id) => {
                let raw = input_model.get(id as usize).copied().unwrap_or(false);
                raw ^ sig.is_inv()
            }
            _ => false,
        }
    }

    pub(crate) fn extract_model(&self, input_model: &[bool]) -> BTreeMap<String, ModelVal> {
        let mut out = BTreeMap::new();
        for (name, val) in &self.declared {
            match val {
                TermVal::Bool(s) => {
                    out.insert(
                        name.clone(),
                        ModelVal::Bool(self.eval_signal_from_inputs(*s, input_model)),
                    );
                }
                TermVal::Bv(bv) => {
                    let bits: Vec<bool> = bv
                        .bits
                        .iter()
                        .map(|&s| self.eval_signal_from_inputs(s, input_model))
                        .collect();
                    out.insert(name.clone(), ModelVal::BvHex(bits_to_hex_string(&bits)));
                }
                TermVal::Array(_) => {}
            }
        }
        out
    }

    pub(crate) fn extract_model_from_sat(&self) -> BTreeMap<String, ModelVal> {
        let mut out = BTreeMap::new();
        let eval_sig = |sig: Signal| -> bool {
            if let Some(b) = sig.const_bool() {
                return b;
            }
            if let Some(lit) = self.solver.lowerer.try_cached_lit(sig) {
                return self.solver.sat.lit_val(lit) == 1;
            }
            false
        };
        for (name, val) in &self.declared {
            match val {
                TermVal::Bool(s) => {
                    out.insert(name.clone(), ModelVal::Bool(eval_sig(*s)));
                }
                TermVal::Bv(bv) => {
                    let bits: Vec<bool> = bv.bits.iter().map(|&s| eval_sig(s)).collect();
                    out.insert(name.clone(), ModelVal::BvHex(bits_to_hex_string(&bits)));
                }
                TermVal::Array(_) => {}
            }
        }
        out
    }

    /// Solve the current assertions incrementally with lazy CEGAR Ackermannization for
    /// bounded `QF_ABV` / `QF_UFBV` / `QF_AUFBV`.
    pub(crate) fn solve_with_lazy_ackermann(&mut self, deadline: Option<Instant>) -> SolveStatus {
        for &sig in &self.assertions {
            if sig == Signal::FALSE {
                return SolveStatus::Unsat;
            }
            if sig == Signal::TRUE {
                continue;
            }
            let lit = self
                .solver
                .lowerer
                .lower(&self.solver.circuit, &mut self.solver.sat, sig);
            if !self.solver.sat.add_unit(lit) {
                return SolveStatus::Unsat;
            }
        }
        loop {
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    return SolveStatus::Unknown;
                }
            }
            let status = self
                .solver
                .sat
                .solve_with_assumptions_deadline(&[], None, deadline);
            if status != SolveStatus::Sat {
                return status;
            }
            if !self.has_congruence_pairs() {
                return SolveStatus::Sat;
            }
            let node_vals = self.eval_all_nodes_from_sat();
            let violated = self.encode_violated_congruence_axioms(&node_vals);
            if violated.is_empty() {
                return SolveStatus::Sat;
            }
            for ax in violated {
                if ax == Signal::FALSE {
                    self.solver.sat.add_clause(&[]);
                    return SolveStatus::Unsat;
                }
                if ax != Signal::TRUE {
                    let lit = self
                        .solver
                        .lowerer
                        .lower(&self.solver.circuit, &mut self.solver.sat, ax);
                    if !self.solver.sat.add_unit(lit) {
                        return SolveStatus::Unsat;
                    }
                }
            }
        }
    }
}

/// Parse and solve a `QF_BV` / bounded `QF_AUFBV` SMT-LIB2 script with optional FRAIG
/// SAT-sweeping and wall-clock timeout.
pub fn solve_smt2(
    smt2: &str,
    timeout_ms: u64,
    produce_model: bool,
    enable_fraig: bool,
) -> Result<Smt2SolveResult, String> {
    solve_smt2_with_cuts(smt2, timeout_ms, produce_model, enable_fraig, false)
}

/// Extended `solve_smt2` with optional untrusted structural cut-lemma emission (`emit_cuts`).
///
/// - Supports `QF_BV`, plus bounded `QF_ABV` / `QF_UFBV` / `QF_AUFBV` via exact read-over-write
///   elimination (`RingPoly` non-aliasing shortcuts) and lazy CEGAR Ackermannization (`<= 64` sites).
/// - Cleanly returns `Unknown` on array extensionality `(= m1 m2)`, nested/non-BV arrays,
///   non-BV UFs, or queries exceeding the 64-site Ackermann budget.
/// - Slices dead `define-fun` SSA definitions (unused x86 flags, dead registers/upper lanes)
///   via backward AST Cone-of-Influence reachability BEFORE lowering to AIG gates.
/// - When `emit_cuts` is true and the query is `Unsat`, emits bottom-up untrusted `(lhs, rhs)`
///   SSA equivalence hints that a second independent solver (Bitwuzla / Yices2) can prove
///   inductively with zero trust in `pare-bv-sat`.
pub fn solve_smt2_with_cuts(
    smt2: &str,
    timeout_ms: u64,
    produce_model: bool,
    enable_fraig: bool,
    emit_cuts: bool,
) -> Result<Smt2SolveResult, String> {
    solve_smt2_full(smt2, timeout_ms, produce_model, enable_fraig, emit_cuts, 0)
}

/// Full `solve_smt2` entry point with optional cut-lemma emission and COI thread cap
/// (`max_threads == 0` = auto up to 8 cores, `1` = zero-spawn sequential COI lanes).
pub fn solve_smt2_full(
    smt2: &str,
    timeout_ms: u64,
    produce_model: bool,
    enable_fraig: bool,
    emit_cuts: bool,
    max_threads: usize,
) -> Result<Smt2SolveResult, String> {
    solve_smt2_with_options(
        smt2,
        timeout_ms,
        produce_model,
        enable_fraig,
        emit_cuts,
        max_threads,
        CutPlanOptions::default(),
    )
}

/// Full `solve_smt2` entry point with explicit `CutPlanOptions` for wide-lane coalescing.
pub fn solve_smt2_with_options(
    smt2: &str,
    timeout_ms: u64,
    produce_model: bool,
    enable_fraig: bool,
    emit_cuts: bool,
    max_threads: usize,
    cut_opts: CutPlanOptions,
) -> Result<Smt2SolveResult, String> {
    let t0 = Instant::now();
    let deadline = if timeout_ms > 0 {
        Some(t0 + Duration::from_millis(timeout_ms))
    } else {
        None
    };

    let commands = parse_commands(smt2)?;

    // If the script uses incremental `(push)` / `(pop)` scopes, execute via `Smt2Session`!
    let has_push_pop = commands.iter().any(|c| {
        matches!(
            c.as_list().and_then(|l| l.first()).and_then(Sexp::sym),
            Some("push" | "pop")
        )
    });
    if has_push_pop {
        let mut sess = Smt2Session::new();
        let results = sess.exec_commands(&commands, timeout_ms, produce_model)?;
        let last = results.into_iter().last().unwrap_or(SessionCheckResult {
            status: SolveStatus::Sat,
            elapsed_us: t0.elapsed().as_micros(),
            model: BTreeMap::new(),
            reason: None,
        });
        return Ok(Smt2SolveResult {
            status: last.status,
            elapsed_us: t0.elapsed().as_micros(),
            model: last.model,
            fraig_merges: 0,
            fraig_const_merges: 0,
            fraig_sat_checks: 0,
            aig_nodes: sess.aig_nodes(),
            dead_defs_sliced: 0,
            cuts: Vec::new(),
            cut_plan: Vec::new(),
            cut_plan_capped: false,
            reason: last.reason,
        });
    }

    // --- Pre-pass: Backward AST COI slicing over 0-arg `define-fun`s & macro defs ---
    // Slices dead x86 status flags (CF/OF/ZF/SF/PF/AF) and unreferenced upper lanes BEFORE
    // a single AIG gate is allocated!
    let active_len = commands
        .iter()
        .position(|c| {
            c.as_list()
                .and_then(|l| l.first())
                .and_then(Sexp::sym)
                == Some("check-sat")
        })
        .map(|i| i + 1)
        .unwrap_or(commands.len());
    let active_cmds = &commands[..active_len];

    let live_defs = compute_live_defs(active_cmds);
    let top_goal_pairs = if emit_cuts {
        collect_top_distinct_pairs(active_cmds)
    } else {
        HashSet::new()
    };

    let (var_bounds, bound_assert_idxs, bounds_unsat) = extract_precondition_var_bounds(active_cmds);
    let (has_bvmul, has_array) = scan_smt2_features(active_cmds);

    let mut ctx = Smt2Ctx::new();
    ctx.var_bounds = var_bounds;
    // Gate off word-level RingTable/BvMeta hashing on huge pure-bitwise/XOR SIMD miters
    // (`>= 100 KB`, 0 `bvmul`, no arrays, no precondition bounds) to eliminate lowering overhead!
    ctx.enable_ring = !(smt2.len() >= 100_000 && !has_bvmul && !has_array && ctx.var_bounds.is_empty());
    ctx.enable_word_cuts = has_bvmul;
    ctx.word_cut_deadline = deadline;
    let mut saw_check_sat = false;
    let mut dead_defs_sliced = 0usize;
    let mut named_defs: Vec<NamedDef> = Vec::new();

    for (cmd_idx, cmd) in active_cmds.iter().enumerate() {
        let Some(items) = cmd.as_list() else {
            continue;
        };
        let Some(head) = items.first().and_then(Sexp::sym) else {
            continue;
        };
        match head {
            "set-logic" | "set-option" | "set-info" | "get-model" | "get-value" | "exit" => {}
            "declare-const" => {
                if items.len() != 3 {
                    return Err("declare-const expects 2 args".to_string());
                }
                let name = items[1]
                    .sym()
                    .ok_or_else(|| "declare-const name must be symbol".to_string())?;
                match ctx.parse_sort(&items[2]) {
                    Ok(sort) => {
                        ctx.declare_var(name, sort);
                    }
                    Err(LowerError::Unsupported(u)) => {
                        return Ok(unsupported_result(t0, &ctx, dead_defs_sliced, u.0));
                    }
                    Err(LowerError::Parse(e)) => return Err(e),
                }
            }
            "declare-fun" => {
                if items.len() != 4 {
                    return Err("declare-fun expects 3 args".to_string());
                }
                let name = items[1]
                    .sym()
                    .ok_or_else(|| "declare-fun name must be symbol".to_string())?;
                let arg_sorts = items[2]
                    .as_list()
                    .ok_or_else(|| "declare-fun arg sorts must be list".to_string())?;
                if arg_sorts.is_empty() {
                    match ctx.parse_sort(&items[3]) {
                        Ok(sort) => {
                            ctx.declare_var(name, sort);
                        }
                        Err(LowerError::Unsupported(u)) => {
                            return Ok(unsupported_result(t0, &ctx, dead_defs_sliced, u.0));
                        }
                        Err(LowerError::Parse(e)) => return Err(e),
                    }
                } else {
                    match ctx.declare_uf(name, arg_sorts, &items[3]) {
                        Ok(_) => {}
                        Err(LowerError::Unsupported(u)) => {
                            return Ok(unsupported_result(t0, &ctx, dead_defs_sliced, u.0));
                        }
                        Err(LowerError::Parse(e)) => return Err(e),
                    }
                }
            }
            "define-fun" => {
                if items.len() != 5 {
                    return Err("define-fun expects 4 args".to_string());
                }
                let name = items[1]
                    .sym()
                    .ok_or_else(|| "define-fun name must be symbol".to_string())?;
                let params_list = items[2]
                    .as_list()
                    .ok_or_else(|| "define-fun params must be list".to_string())?;
                let sort = match ctx.parse_sort(&items[3]) {
                    Ok(s) => s,
                    Err(LowerError::Unsupported(u)) => {
                        return Ok(unsupported_result(t0, &ctx, dead_defs_sliced, u.0));
                    }
                    Err(LowerError::Parse(e)) => return Err(e),
                };
                if params_list.is_empty() {
                    // Dead-flag / dead-SSA COI slicing: skip unreferenced 0-arg defs!
                    if !live_defs.contains(name) {
                        dead_defs_sliced += 1;
                        continue;
                    }
                    // 0-arg SSA definition (hot path for `pare_x86_core/solver.py` Printer!):
                    // evaluate once and store directly in globals!
                    match ctx.lower_term(&items[4]) {
                        Ok(val) => {
                            let is_bare_alias = items[4].sym().is_some();
                            if ctx.enable_word_cuts {
                                if let TermVal::Bv(ref bv) = val {
                                    ctx.register_word_candidate(bv);
                                }
                            }
                            if emit_cuts && !matches!(val, TermVal::Array(_)) {
                                let is_const = val.is_const();
                                if !is_bare_alias && !is_const {
                                    let width = match sort {
                                        DeclSort::Bool => 0,
                                        DeclSort::BitVec(w) => w,
                                        DeclSort::Array { .. } => 0,
                                    };
                                    let def_order = named_defs.len();
                                    named_defs.push(NamedDef {
                                        name: name.to_string(),
                                        def_order,
                                        width,
                                        val: val.clone(),
                                    });
                                }
                            }
                            ctx.globals.insert(name.to_string(), val);
                        }
                        Err(LowerError::Unsupported(u)) => {
                            return Ok(unsupported_result(t0, &ctx, dead_defs_sliced, u.0));
                        }
                        Err(LowerError::Parse(e)) => return Err(e),
                    }
                } else {
                    let mut pnames = Vec::with_capacity(params_list.len());
                    for p in params_list {
                        let pair = p
                            .as_list()
                            .ok_or_else(|| "define-fun param must be (name sort)".to_string())?;
                        if pair.len() != 2 {
                            return Err("define-fun param must have 2 elements".to_string());
                        }
                        pnames.push(
                            pair[0]
                                .sym()
                                .ok_or_else(|| "define-fun param name must be symbol".to_string())?
                                .to_string(),
                        );
                    }
                    ctx.macros.insert(
                        name.to_string(),
                        MacroDef {
                            params: pnames,
                            body: OwnedSexp::from_sexp(&items[4]),
                        },
                    );
                }
            }
            "assert" => {
                if items.len() != 2 {
                    return Err("assert expects 1 arg".to_string());
                }
                let prev_bypass = ctx.bypass_interval_cmp;
                if bound_assert_idxs.contains(&cmd_idx) {
                    ctx.bypass_interval_cmp = true;
                }
                let lowered = ctx.lower_term(&items[1]);
                ctx.bypass_interval_cmp = prev_bypass;
                match lowered {
                    Ok(val) => {
                        let sig = val.as_bool()?;
                        ctx.assertions.push(sig);
                    }
                    Err(LowerError::Unsupported(u)) => {
                        return Ok(unsupported_result(t0, &ctx, dead_defs_sliced, u.0));
                    }
                    Err(LowerError::Parse(e)) => return Err(e),
                }
            }
            "check-sat" => {
                saw_check_sat = true;
                break;
            }
            other => {
                return Ok(unsupported_result(
                    t0,
                    &ctx,
                    dead_defs_sliced,
                    format!("unsupported SMT-LIB2 command '{other}'"),
                ));
            }
        }
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                return Ok(Smt2SolveResult {
                    status: SolveStatus::Unknown,
                    elapsed_us: t0.elapsed().as_micros(),
                    model: BTreeMap::new(),
                    fraig_merges: ctx.word_cut_merges,
                    fraig_const_merges: 0,
                    fraig_sat_checks: ctx.word_cut_checks,
                    aig_nodes: ctx.solver.circuit.num_nodes(),
                    dead_defs_sliced,
                    cuts: Vec::new(),
                    cut_plan: Vec::new(),
                    cut_plan_capped: false,
                    reason: Some("timeout during parsing/lowering".to_string()),
                });
            }
        }
    }

    let _ = saw_check_sat;
    if bounds_unsat {
        return Ok(Smt2SolveResult {
            status: SolveStatus::Unsat,
            elapsed_us: t0.elapsed().as_micros(),
            model: BTreeMap::new(),
            fraig_merges: ctx.word_cut_merges,
            fraig_const_merges: 0,
            fraig_sat_checks: ctx.word_cut_checks,
            aig_nodes: ctx.solver.circuit.num_nodes(),
            dead_defs_sliced,
            cuts: Vec::new(),
            cut_plan: Vec::new(),
            cut_plan_capped: false,
            reason: None,
        });
    }

    // If multiple Ackermann sites share a base array or UF symbol, solve incrementally
    // via lazy CEGAR congruence refinement. Pure QF_BV (and read-over-write queries that
    // collapse to <= 1 site per base array) stay on the zero-overhead FRAIG + COI fast path!
    if ctx.has_congruence_pairs() {
        let status = ctx.solve_with_lazy_ackermann(deadline);
        let aig_nodes = ctx.solver.circuit.num_nodes();
        let model = if produce_model && status == SolveStatus::Sat {
            ctx.extract_model_from_sat()
        } else {
            BTreeMap::new()
        };
        return Ok(Smt2SolveResult {
            status,
            elapsed_us: t0.elapsed().as_micros(),
            model,
            fraig_merges: ctx.word_cut_merges,
            fraig_const_merges: 0,
            fraig_sat_checks: ctx.word_cut_checks,
            aig_nodes,
            dead_defs_sliced,
            cuts: Vec::new(),
            cut_plan: Vec::new(),
            cut_plan_capped: false,
            reason: if status == SolveStatus::Unknown {
                Some("timeout".to_string())
            } else {
                None
            },
        });
    }

    let aig_nodes = ctx.solver.circuit.num_nodes();
    let res = coi_partition_and_solve_opts(
        &ctx.solver.circuit,
        &ctx.assertions,
        deadline,
        enable_fraig,
        max_threads,
        !has_bvmul,
    );

    let model = if produce_model && res.status == SolveStatus::Sat {
        ctx.extract_model(&res.input_model)
    } else {
        BTreeMap::new()
    };

    let (cuts, cut_plan, cut_plan_capped) =
        if emit_cuts && res.status == SolveStatus::Unsat && named_defs.len() >= 2 && ctx.ack_sites.is_empty() {
            let c = discover_cut_lemmas(&ctx.solver.circuit, &named_defs, &top_goal_pairs);
            let (plan, capped) = build_cut_plan(active_cmds, &c, cut_opts);
            (c, plan, capped)
        } else {
            (Vec::new(), Vec::new(), false)
        };

    Ok(Smt2SolveResult {
        status: res.status,
        elapsed_us: t0.elapsed().as_micros(),
        model,
        fraig_merges: res.merges + ctx.word_cut_merges,
        fraig_const_merges: res.const_merges,
        fraig_sat_checks: res.sat_checks + ctx.word_cut_checks,
        aig_nodes,
        dead_defs_sliced,
        cuts,
        cut_plan,
        cut_plan_capped,
        reason: if res.status == SolveStatus::Unknown {
            Some("timeout".to_string())
        } else {
            None
        },
    })
}

/// Extract exact unsigned intervals `[lo, hi]` for declared `BitVec(w <= 256)` variables
/// from top-level `(assert (bvule/bvult/bvuge/bvugt/= var const))` preconditions (and `(and ...)`).
/// Returns `(var_bounds, contributing_cmd_indices, contradictory_bounds)`.
fn extract_precondition_var_bounds(
    commands: &[Sexp<'_>],
) -> (HashMap<String, UInterval>, HashSet<usize>, bool) {
    let mut var_widths: HashMap<&str, usize> = HashMap::new();
    for cmd in commands {
        let Some(items) = cmd.as_list() else { continue };
        match items.first().and_then(Sexp::sym) {
            Some("declare-const") if items.len() == 3 => {
                if let (Some(name), Some(w)) = (items[1].sym(), parse_bv_sort_width(&items[2])) {
                    if w <= 256 {
                        var_widths.insert(name, w);
                    }
                }
            }
            Some("declare-fun") if items.len() == 4 => {
                if items[2].as_list().is_some_and(|a| a.is_empty()) {
                    if let (Some(name), Some(w)) = (items[1].sym(), parse_bv_sort_width(&items[3]))
                    {
                        if w <= 256 {
                            var_widths.insert(name, w);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let mut bounds: HashMap<String, UInterval> = HashMap::new();
    let mut contributing: HashSet<usize> = HashSet::new();
    let mut unsat = false;

    for (cmd_idx, cmd) in commands.iter().enumerate() {
        let Some(items) = cmd.as_list() else { continue };
        if items.first().and_then(Sexp::sym) != Some("assert") || items.len() != 2 {
            continue;
        }
        let mut stack = vec![&items[1]];
        while let Some(expr) = stack.pop() {
            let Some(list) = expr.as_list() else { continue };
            let Some(head) = list.first().and_then(Sexp::sym) else {
                continue;
            };
            if head == "and" {
                for sub in &list[1..] {
                    stack.push(sub);
                }
                continue;
            }
            if list.len() != 3 {
                continue;
            }
            let cmp = match head {
                "bvule" | "bvult" | "bvuge" | "bvugt" | "=" => head,
                _ => continue,
            };
            let (var_name, cval, cw, swapped) =
                if let (Some(vn), Some((cv, cw))) = (list[1].sym(), parse_bv_const_u256(&list[2])) {
                    (vn, cv, cw, false)
                } else if let (Some((cv, cw)), Some(vn)) =
                    (parse_bv_const_u256(&list[1]), list[2].sym())
                {
                    (vn, cv, cw, true)
                } else {
                    continue;
                };
            let Some(&vw) = var_widths.get(var_name) else {
                continue;
            };
            if vw != cw {
                continue;
            }
            let mask = U256::mask(vw);
            let eff_cmp = match (cmp, swapped) {
                ("bvule", true) => "bvuge",
                ("bvult", true) => "bvugt",
                ("bvuge", true) => "bvule",
                ("bvugt", true) => "bvult",
                (other, _) => other,
            };
            let iv = bounds
                .entry(var_name.to_string())
                .or_insert_with(|| UInterval::full(vw));
            contributing.insert(cmd_idx);
            match eff_cmp {
                "=" => {
                    if cval < iv.lo || cval > iv.hi {
                        unsat = true;
                    } else {
                        iv.lo = cval;
                        iv.hi = cval;
                    }
                }
                "bvule" => {
                    iv.hi = iv.hi.min(cval);
                    if iv.lo > iv.hi {
                        unsat = true;
                    }
                }
                "bvult" => {
                    if cval.is_zero() {
                        unsat = true;
                    } else {
                        iv.hi = iv.hi.min(cval.wrapping_sub(U256::ONE));
                        if iv.lo > iv.hi {
                            unsat = true;
                        }
                    }
                }
                "bvuge" => {
                    iv.lo = iv.lo.max(cval);
                    if iv.lo > iv.hi {
                        unsat = true;
                    }
                }
                "bvugt" => {
                    if cval >= mask {
                        unsat = true;
                    } else {
                        iv.lo = iv.lo.max(cval.wrapping_add(U256::ONE));
                        if iv.lo > iv.hi {
                            unsat = true;
                        }
                    }
                }
                _ => {}
            }
        }
    }

    (bounds, contributing, unsat)
}

fn parse_bv_sort_width(sexp: &Sexp<'_>) -> Option<usize> {
    let items = sexp.as_list()?;
    if items.len() == 3 && items[0].sym() == Some("_") && items[1].sym() == Some("BitVec") {
        items[2].sym()?.parse::<usize>().ok().filter(|&w| w >= 1)
    } else {
        None
    }
}

fn parse_bv_const_u256(sexp: &Sexp<'_>) -> Option<(U256, usize)> {
    match sexp {
        Sexp::Atom(s) if s.starts_with("#x") => {
            let bv = Bv::from_hex_str(&s[2..]).ok()?;
            let cbits = bv.as_const_bits()?;
            Some((U256::from_bool_bits(&cbits)?, bv.width()))
        }
        Sexp::Atom(s) if s.starts_with("#b") => {
            let bv = Bv::from_bin_str(&s[2..]).ok()?;
            let cbits = bv.as_const_bits()?;
            Some((U256::from_bool_bits(&cbits)?, bv.width()))
        }
        Sexp::List(items) if items.len() == 3 && items[0].sym() == Some("_") => {
            let dec = items[1].sym()?.strip_prefix("bv")?;
            if dec.is_empty() || !dec.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
            let w: usize = items[2].sym()?.parse().ok()?;
            if w == 0 || w > 256 {
                return None;
            }
            let bv = Bv::from_decimal_str(dec, w).ok()?;
            let cbits = bv.as_const_bits()?;
            Some((U256::from_bool_bits(&cbits)?, w))
        }
        _ => None,
    }
}

pub(crate) struct NamedDef {
    pub(crate) name: String,
    pub(crate) def_order: usize,
    pub(crate) width: usize,
    pub(crate) val: TermVal,
}

/// Iterative backward AST reachability from all `(assert ...)` expressions to find
/// the conservative set of live `define-fun` names before bit-blasting.
fn compute_live_defs<'a>(commands: &'a [Sexp<'a>]) -> HashSet<&'a str> {
    let mut def_bodies: HashMap<&'a str, Vec<&'a Sexp<'a>>> = HashMap::new();
    let mut worklist: Vec<&'a str> = Vec::new();

    for cmd in commands {
        let Some(items) = cmd.as_list() else {
            continue;
        };
        let Some(head) = items.first().and_then(Sexp::sym) else {
            continue;
        };
        match head {
            "define-fun" if items.len() == 5 => {
                if let Some(name) = items[1].sym() {
                    def_bodies.entry(name).or_default().push(&items[4]);
                }
            }
            "assert" if items.len() == 2 => {
                collect_symbols_iter(&items[1], &mut worklist);
            }
            _ => {}
        }
    }

    let mut live: HashSet<&'a str> = HashSet::with_capacity(def_bodies.len().min(worklist.len() * 4));
    while let Some(sym) = worklist.pop() {
        if let Some(bodies) = def_bodies.get(sym) {
            if live.insert(sym) {
                for &body in bodies {
                    collect_symbols_iter(body, &mut worklist);
                }
            }
        }
    }
    live
}

fn collect_symbols_iter<'a>(root: &'a Sexp<'a>, out: &mut Vec<&'a str>) {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node {
            Sexp::Atom(s) | Sexp::Quoted(s) => out.push(*s),
            Sexp::List(children) => {
                for c in children {
                    stack.push(c);
                }
            }
        }
    }
}

/// Extract direct top-level `(distinct a b)` / `(not (= a b))` symbol pairs from assertions
/// so we don't emit the monolithic final goal itself as a redundant self-cut.
fn collect_top_distinct_pairs<'a>(commands: &'a [Sexp<'a>]) -> HashSet<(&'a str, &'a str)> {
    let mut pairs = HashSet::new();
    for cmd in commands {
        let Some(items) = cmd.as_list() else {
            continue;
        };
        if items.first().and_then(Sexp::sym) != Some("assert") || items.len() != 2 {
            continue;
        }
        let Some(body) = items[1].as_list() else {
            continue;
        };
        match body.first().and_then(Sexp::sym) {
            Some("distinct") if body.len() == 3 => {
                if let (Some(a), Some(b)) = (body[1].sym(), body[2].sym()) {
                    pairs.insert((a, b));
                    pairs.insert((b, a));
                }
            }
            Some("not") if body.len() == 2 => {
                if let Some(inner) = body[1].as_list() {
                    if inner.first().and_then(Sexp::sym) == Some("=") && inner.len() == 3 {
                        if let (Some(a), Some(b)) = (inner[1].sym(), inner[2].sym()) {
                            pairs.insert((a, b));
                            pairs.insert((b, a));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    pairs
}

/// Discover bottom-up untrusted structural/simulation cut lemmas `(= lhs rhs)` across live
/// named SSA `define-fun`s using a single 256-pattern x86-edge simulation pass.
pub(crate) fn discover_cut_lemmas(
    circuit: &crate::aig::Circuit,
    named_defs: &[NamedDef],
    top_goal_pairs: &HashSet<(&str, &str)>,
) -> Vec<CutLemma> {
    let mut seeds: Vec<Signal> = Vec::new();
    for d in named_defs {
        match &d.val {
            TermVal::Bool(s) => seeds.push(*s),
            TermVal::Bv(bv) => seeds.extend_from_slice(&bv.bits),
            TermVal::Array(_) => {}
        }
    }
    let order = circuit.reachable_topo(&seeds);
    let sim = simulate_circuit_256(circuit, &order);

    // Group definitions by (width, 128-bit fingerprint) and verify exact bit-by-bit 256-pattern match!
    let mut buckets: HashMap<(usize, u64, u64), Vec<usize>> = HashMap::with_capacity(named_defs.len());
    for (idx, d) in named_defs.iter().enumerate() {
        let (h1, h2) = hash_term_sim(&d.val, &sim);
        buckets.entry((d.width, h1, h2)).or_default().push(idx);
    }

    let mut raw_cuts: Vec<(usize, CutLemma)> = Vec::new();
    for group in buckets.into_values() {
        if group.len() < 2 {
            continue;
        }
        // Partition bucket into exact bit-for-bit 256-pattern equivalence sub-classes.
        let mut classes: Vec<Vec<usize>> = Vec::new();
        for idx in group {
            let mut placed = false;
            for cls in &mut classes {
                if terms_match_sim(&named_defs[cls[0]].val, &named_defs[idx].val, &sim) {
                    cls.push(idx);
                    placed = true;
                    break;
                }
            }
            if !placed {
                classes.push(vec![idx]);
            }
        }
        for mut cls in classes {
            if cls.len() < 2 {
                continue;
            }
            cls.sort_by_key(|&i| named_defs[i].def_order);
            let rep = &named_defs[cls[0]];
            for &other_idx in &cls[1..] {
                let other = &named_defs[other_idx];
                if top_goal_pairs.contains(&(rep.name.as_str(), other.name.as_str())) {
                    continue;
                }
                let structural_match = terms_structurally_equal(&rep.val, &other.val);
                let order_key = rep.def_order.max(other.def_order);
                raw_cuts.push((
                    order_key,
                    CutLemma {
                        lhs: rep.name.clone(),
                        rhs: other.name.clone(),
                        width: rep.width,
                        structural_match,
                    },
                ));
            }
        }
    }

    // Order strictly bottom-up in SSA definition order so an independent solver can verify
    // each cut assuming all earlier cuts!
    raw_cuts.sort_by_key(|(ord, _)| *ord);
    const MAX_CUTS: usize = 2048;
    raw_cuts.truncate(MAX_CUTS);
    raw_cuts.into_iter().map(|(_, c)| c).collect()
}

/// Fast iterative AST scan detecting whether the active SMT-LIB2 commands use `bvmul`
/// or `Array`/`select`/`store` (used to gate off `RingTable` on huge pure-bitwise SIMD miters).
fn scan_smt2_features(commands: &[Sexp<'_>]) -> (bool, bool) {
    let mut has_bvmul = false;
    let mut has_array = false;
    let mut stack: Vec<&Sexp<'_>> = commands.iter().collect();
    while let Some(node) = stack.pop() {
        match node {
            Sexp::Atom(s) | Sexp::Quoted(s) => match *s {
                "bvmul" => has_bvmul = true,
                "Array" | "select" | "store" => has_array = true,
                _ => {}
            },
            Sexp::List(children) => {
                for c in children {
                    stack.push(c);
                }
            }
        }
        if has_bvmul && has_array {
            break;
        }
    }
    (has_bvmul, has_array)
}

fn hash_term_sim(val: &TermVal, sim: &[[u64; 4]]) -> (u64, u64) {
    let mut h1: u64 = 0x517C_C1B7_2722_0A95;
    let mut h2: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut mix = |w: [u64; 4]| {
        for x in w {
            h1 = (h1 ^ x).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            h1 ^= h1 >> 31;
            h2 = h2.rotate_left(13).wrapping_add(x ^ 0x94D0_49BB_1331_11EB);
        }
    };
    match val {
        TermVal::Bool(s) => mix(eval_sig_sim(sim, *s)),
        TermVal::Bv(bv) => {
            for &s in &bv.bits {
                mix(eval_sig_sim(sim, s));
            }
        }
        TermVal::Array(_) => {}
    }
    (h1, h2)
}

fn terms_match_sim(a: &TermVal, b: &TermVal, sim: &[[u64; 4]]) -> bool {
    match (a, b) {
        (TermVal::Bool(sa), TermVal::Bool(sb)) => eval_sig_sim(sim, *sa) == eval_sig_sim(sim, *sb),
        (TermVal::Bv(ba), TermVal::Bv(bb)) => {
            ba.bits.len() == bb.bits.len()
                && ba
                    .bits
                    .iter()
                    .zip(&bb.bits)
                    .all(|(&sa, &sb)| eval_sig_sim(sim, sa) == eval_sig_sim(sim, sb))
        }
        _ => false,
    }
}

fn terms_structurally_equal(a: &TermVal, b: &TermVal) -> bool {
    match (a, b) {
        (TermVal::Bool(sa), TermVal::Bool(sb)) => sa == sb,
        (TermVal::Bv(ba), TermVal::Bv(bb)) => ba.bits == bb.bits,
        _ => false,
    }
}

fn collect_coi_def_names(
    roots: &[&str],
    defs: &HashMap<String, (OwnedSexp, OwnedSexp)>,
    subst: &HashMap<String, String>,
) -> HashSet<String> {
    let mut live = HashSet::new();
    let mut worklist: Vec<String> = roots
        .iter()
        .map(|s| resolve_subst(subst, s).to_string())
        .collect();
    let mut syms = Vec::new();
    while let Some(sym) = worklist.pop() {
        let resolved = resolve_subst(subst, &sym).to_string();
        if let Some((_, body)) = defs.get(&resolved) {
            if live.insert(resolved) {
                syms.clear();
                collect_owned_syms(body, &mut syms);
                for &s in &syms {
                    worklist.push(s.to_string());
                }
            }
        }
    }
    live
}

/// Build a pruned, coalesced, self-contained, symbol-substituted SMT-LIB2 cut plan
/// `[lemma_0, ..., reduced_goal]` from bottom-up untrusted cuts `cuts`.
///
/// Returns `(cut_plan, cut_plan_capped)`:
/// - Legacy mode (`hard_max_cut_steps == 0 && max_cut_plan_bytes == 0`): preserves legacy
///   unbounded wave-coalesced behavior with `cut_plan_capped = false`.
/// - Opt-in hard-capped mode (`hard_max_cut_steps > 0 || max_cut_plan_bytes > 0`): uses O(N+E)
///   topological wave leveling, syntactic pre-pruning, wave striding + quota packing, shared
///   proved-frontier abstraction, and streaming byte-budget checks (serializing the final
///   reduced step first so uncompactable queries abort in milliseconds).
fn build_cut_plan(
    active_cmds: &[Sexp<'_>],
    cuts: &[CutLemma],
    opts: CutPlanOptions,
) -> (Vec<String>, bool) {
    if cuts.is_empty() {
        return (Vec::new(), false);
    }
    // Any valid cut_plan needs at least 2 steps (1 lemma + 1 final reduced goal).
    if opts.hard_max_cut_steps == 1 {
        return (Vec::new(), true);
    }

    let mut decl_order: Vec<String> = Vec::new();
    let mut decl_cmds: HashMap<String, String> = HashMap::new();
    let mut macro_cmds: HashMap<String, (String, OwnedSexp)> = HashMap::new();
    let mut def_order: Vec<String> = Vec::new();
    let mut defs: HashMap<String, (OwnedSexp, OwnedSexp)> = HashMap::with_capacity(active_cmds.len());
    let mut pre_asserts: Vec<OwnedSexp> = Vec::new();
    let mut goal_asserts: Vec<OwnedSexp> = Vec::new();

    for cmd in active_cmds {
        let Some(items) = cmd.as_list() else {
            continue;
        };
        let Some(head) = items.first().and_then(Sexp::sym) else {
            continue;
        };
        match head {
            "declare-const" if items.len() == 3 => {
                if let Some(name) = items[1].sym() {
                    let s = name.to_string();
                    let owned = OwnedSexp::from_sexp(cmd);
                    decl_order.push(s.clone());
                    decl_cmds.insert(s, owned_sexp_to_smt2(&owned));
                }
            }
            "declare-fun" if items.len() == 4 => {
                if let Some(name) = items[1].sym() {
                    let s = name.to_string();
                    let owned = OwnedSexp::from_sexp(cmd);
                    decl_order.push(s.clone());
                    decl_cmds.insert(s, owned_sexp_to_smt2(&owned));
                }
            }
            "define-fun" if items.len() == 5 => {
                if let (Some(name), Some(params)) = (items[1].sym(), items[2].as_list()) {
                    let s = name.to_string();
                    if params.is_empty() {
                        def_order.push(s.clone());
                        defs.insert(
                            s,
                            (
                                OwnedSexp::from_sexp(&items[3]),
                                OwnedSexp::from_sexp(&items[4]),
                            ),
                        );
                    } else {
                        let owned = OwnedSexp::from_sexp(cmd);
                        macro_cmds.insert(
                            s,
                            (owned_sexp_to_smt2(&owned), OwnedSexp::from_sexp(&items[4])),
                        );
                    }
                }
            }
            "assert" if items.len() == 2 => {
                let expr = OwnedSexp::from_sexp(&items[1]);
                let is_goal = match &expr {
                    OwnedSexp::List(v) => match v.first().and_then(owned_sym) {
                        Some("distinct") => true,
                        Some("not") if v.len() == 2 => matches!(
                            &v[1],
                            OwnedSexp::List(iv) if iv.first().and_then(owned_sym) == Some("=")
                        ),
                        _ => false,
                    },
                    _ => false,
                };
                if is_goal {
                    goal_asserts.push(expr);
                } else {
                    pre_asserts.push(expr);
                }
            }
            _ => {}
        }
    }

    if goal_asserts.is_empty() {
        std::mem::swap(&mut goal_asserts, &mut pre_asserts);
    }

    build_cut_plan_from_parts(
        &decl_order,
        &decl_cmds,
        &macro_cmds,
        &def_order,
        &defs,
        &pre_asserts,
        &goal_asserts,
        cuts,
        opts,
    )
}

/// O(N + E) topological wave leveling over `def_order`.
/// Guarantees every cut in wave `w` only depends on cuts in waves `< w`, so cuts within the
/// same wave are mutually independent.
fn compute_cut_waves_topo(
    def_order: &[String],
    defs: &HashMap<String, (OwnedSexp, OwnedSexp)>,
    macro_cmds: &HashMap<String, (String, OwnedSexp)>,
    cuts: &[CutLemma],
) -> Vec<usize> {
    let num_defs = def_order.len();
    let mut def_to_id: HashMap<&str, usize> = HashMap::with_capacity(num_defs);
    for (id, name) in def_order.iter().enumerate() {
        def_to_id.insert(name.as_str(), id);
    }

    let mut rhs_to_cuts: Vec<Vec<usize>> = vec![Vec::new(); num_defs];
    for (cidx, cut) in cuts.iter().enumerate() {
        if let Some(&rid) = def_to_id.get(cut.rhs.as_str()) {
            rhs_to_cuts[rid].push(cidx);
        }
    }

    let mut out_wave = vec![0usize; num_defs];
    let mut cut_waves = vec![0usize; cuts.len()];
    let mut syms: Vec<&str> = Vec::with_capacity(32);
    let mut macro_stack: Vec<&OwnedSexp> = Vec::new();
    let mut seen_macros: HashSet<&str> = HashSet::new();

    for (id, name) in def_order.iter().enumerate() {
        let mut w = 0usize;
        if let Some((_, body)) = defs.get(name.as_str()) {
            syms.clear();
            collect_owned_syms(body, &mut syms);
            if !macro_cmds.is_empty() {
                seen_macros.clear();
                let mut i = 0;
                while i < syms.len() {
                    let s = syms[i];
                    i += 1;
                    if let Some(&dep_id) = def_to_id.get(s) {
                        if dep_id < id {
                            w = w.max(out_wave[dep_id]);
                        }
                    } else if let Some((_, mbody)) = macro_cmds.get(s) {
                        if seen_macros.insert(s) {
                            macro_stack.clear();
                            macro_stack.push(mbody);
                            while let Some(cur) = macro_stack.pop() {
                                match cur {
                                    OwnedSexp::Atom(a) | OwnedSexp::Quoted(a) => syms.push(a.as_str()),
                                    OwnedSexp::List(v) => macro_stack.extend(v.iter()),
                                }
                            }
                        }
                    }
                }
            } else {
                for &s in &syms {
                    if let Some(&dep_id) = def_to_id.get(s) {
                        if dep_id < id {
                            w = w.max(out_wave[dep_id]);
                        }
                    }
                }
            }
        }
        if rhs_to_cuts[id].is_empty() {
            out_wave[id] = w;
        } else {
            let mut max_cw = w;
            for &cidx in &rhs_to_cuts[id] {
                let lhs_w = def_to_id
                    .get(cuts[cidx].lhs.as_str())
                    .map(|&lid| out_wave[lid])
                    .unwrap_or(0);
                let cw = w.max(lhs_w);
                cut_waves[cidx] = cw;
                max_cw = max_cw.max(cw);
            }
            out_wave[id] = max_cw + 1;
        }
    }

    cut_waves
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_cut_plan_from_parts(
    decl_order: &[String],
    decl_cmds: &HashMap<String, String>,
    macro_cmds: &HashMap<String, (String, OwnedSexp)>,
    def_order: &[String],
    defs: &HashMap<String, (OwnedSexp, OwnedSexp)>,
    pre_asserts: &[OwnedSexp],
    goal_asserts: &[OwnedSexp],
    cuts: &[CutLemma],
    opts: CutPlanOptions,
) -> (Vec<String>, bool) {
    if cuts.is_empty() {
        return (Vec::new(), false);
    }
    if opts.hard_max_cut_steps == 1 {
        return (Vec::new(), true);
    }

    // O(N + E) topological wave leveling across independent lanes.
    let wave_of_cut = compute_cut_waves_topo(def_order, defs, macro_cmds, cuts);

    if opts.hard_max_cut_steps > 0 || opts.max_cut_plan_bytes > 0 {
        return build_cut_plan_hard_capped(
            decl_order,
            decl_cmds,
            macro_cmds,
            def_order,
            defs,
            pre_asserts,
            goal_asserts,
            cuts,
            &wave_of_cut,
            opts,
        );
    }

    // Legacy unbounded behavior (100% backwards-compatible default when hard caps are 0).
    let mut cut_waves: Vec<(usize, usize)> = wave_of_cut
        .iter()
        .enumerate()
        .map(|(idx, &w)| (w, idx))
        .collect();
    cut_waves.sort_unstable();

    let mut subst: HashMap<String, String> = HashMap::new();
    let mut plan: Vec<String> = Vec::new();
    let empty_bound: HashSet<&str> = HashSet::new();

    const MAX_NARROW_BATCH: usize = 8;
    const MAX_NARROW_COI_DEFS: usize = 64;
    let total_wide = cuts.iter().filter(|c| c.width > 16).count();
    let mut max_wide_batch = opts.coalesce_lane_group.max(1);
    if opts.coalesce_max_steps > 0 && total_wide > opts.coalesce_max_steps {
        let target_group = (total_wide + opts.coalesce_max_steps - 1) / opts.coalesce_max_steps;
        max_wide_batch = max_wide_batch.max(target_group);
    }
    let max_wide_coi_defs: usize = if opts.coalesce_max_steps > 0 {
        (max_wide_batch * 48).max(160)
    } else {
        160
    };

    let mut batch_goals: Vec<OwnedSexp> = Vec::new();
    let mut batch_pairs: Vec<(String, String)> = Vec::new();
    let mut batch_rhs: HashSet<String> = HashSet::new();
    let mut batch_coi_defs: HashSet<String> = HashSet::new();
    let mut batch_is_wide = false;

    let flush_batch = |batch_goals: &mut Vec<OwnedSexp>,
                       batch_pairs: &mut Vec<(String, String)>,
                       batch_rhs: &mut HashSet<String>,
                       batch_coi_defs: &mut HashSet<String>,
                       subst: &mut HashMap<String, String>,
                       plan: &mut Vec<String>| {
        if batch_goals.is_empty() {
            return;
        }
        let combined_goal = if batch_goals.len() == 1 {
            batch_goals.pop().unwrap()
        } else {
            let mut or_items = Vec::with_capacity(batch_goals.len() + 1);
            or_items.push(OwnedSexp::Atom("or".to_string()));
            or_items.append(batch_goals);
            OwnedSexp::List(or_items)
        };
        let script = emit_minimal_smt2(
            decl_order,
            decl_cmds,
            macro_cmds,
            def_order,
            defs,
            subst,
            pre_asserts,
            &[combined_goal],
        );
        plan.push(script);
        for (l, r) in batch_pairs.drain(..) {
            subst.insert(r, l);
        }
        batch_rhs.clear();
        batch_coi_defs.clear();
    };

    for (_, cut_idx) in cut_waves {
        let cut = &cuts[cut_idx];
        let mut l = resolve_subst(&subst, &cut.lhs).to_string();
        let mut r = resolve_subst(&subst, &cut.rhs).to_string();
        if l == r {
            continue;
        }
        // If this cut references any `rhs` sitting in the pending batch, flush first
        // so the substitution `r_prev -> l_prev` takes effect before checking pruning!
        if !batch_rhs.is_empty() {
            let coi = collect_coi_def_names(&[&l, &r], &defs, &subst);
            if coi.iter().any(|s| batch_rhs.contains(s)) {
                flush_batch(
                    &mut batch_goals,
                    &mut batch_pairs,
                    &mut batch_rhs,
                    &mut batch_coi_defs,
                    &mut subst,
                    &mut plan,
                );
                l = resolve_subst(&subst, &cut.lhs).to_string();
                r = resolve_subst(&subst, &cut.rhs).to_string();
                if l == r {
                    continue;
                }
            }
        }

        let (Some((_, body_l)), Some((_, body_r))) = (defs.get(&l), defs.get(&r)) else {
            continue;
        };
        if sexp_eq_mod_subst_owned(body_l, body_r, &subst, &empty_bound) {
            // Syntactically identical after earlier cuts — prune redundant lemma for free!
            if !batch_goals.is_empty() {
                flush_batch(
                    &mut batch_goals,
                    &mut batch_pairs,
                    &mut batch_rhs,
                    &mut batch_coi_defs,
                    &mut subst,
                    &mut plan,
                );
            }
            subst.insert(r, l);
            continue;
        }

        let goal = OwnedSexp::List(vec![
            OwnedSexp::Atom("distinct".to_string()),
            sym_to_owned_sexp(&l),
            sym_to_owned_sexp(&r),
        ]);

        let is_wide = cut.width > 16;
        if !batch_goals.is_empty() && batch_is_wide != is_wide {
            flush_batch(
                &mut batch_goals,
                &mut batch_pairs,
                &mut batch_rhs,
                &mut batch_coi_defs,
                &mut subst,
                &mut plan,
            );
        }
        batch_is_wide = is_wide;

        if !is_wide {
            let coi = collect_coi_def_names(&[&l, &r], &defs, &subst);
            let combined_defs = batch_coi_defs.len() + coi.len();
            if !batch_goals.is_empty()
                && (batch_goals.len() >= MAX_NARROW_BATCH || combined_defs > MAX_NARROW_COI_DEFS)
            {
                flush_batch(
                    &mut batch_goals,
                    &mut batch_pairs,
                    &mut batch_rhs,
                    &mut batch_coi_defs,
                    &mut subst,
                    &mut plan,
                );
            }
            batch_coi_defs.extend(coi);
            batch_rhs.insert(r.clone());
            batch_pairs.push((l, r));
            batch_goals.push(goal);
        } else if max_wide_batch > 1 {
            // Coalesce up to `max_wide_batch` independent wide (`>= 32`-bit) lane cuts in the
            // same topological wave (slashes Bitwuzla subprocess/parse calls on AVX-512!).
            let coi = collect_coi_def_names(&[&l, &r], &defs, &subst);
            let combined_defs = batch_coi_defs.len() + coi.len();
            if !batch_goals.is_empty()
                && (batch_goals.len() >= max_wide_batch || combined_defs > max_wide_coi_defs)
            {
                flush_batch(
                    &mut batch_goals,
                    &mut batch_pairs,
                    &mut batch_rhs,
                    &mut batch_coi_defs,
                    &mut subst,
                    &mut plan,
                );
            }
            batch_coi_defs.extend(coi);
            batch_rhs.insert(r.clone());
            batch_pairs.push((l, r));
            batch_goals.push(goal);
        } else {
            // Isolated 1-per-script wide arithmetic cuts (`coalesce_lane_group == 1`).
            let script = emit_minimal_smt2(
                decl_order,
                decl_cmds,
                macro_cmds,
                def_order,
                defs,
                &subst,
                pre_asserts,
                &[goal],
            );
            plan.push(script);
            subst.insert(r, l);
        }
    }

    flush_batch(
        &mut batch_goals,
        &mut batch_pairs,
        &mut batch_rhs,
        &mut batch_coi_defs,
        &mut subst,
        &mut plan,
    );

    if plan.is_empty() {
        return (Vec::new(), false);
    }

    // Final reduced goal with ALL cut substitutions applied!
    let reduced_goals: Vec<OwnedSexp> = goal_asserts
        .iter()
        .map(|g| subst_owned(g, &subst, &empty_bound))
        .collect();
    let final_script = emit_minimal_smt2(
        decl_order,
        decl_cmds,
        macro_cmds,
        def_order,
        defs,
        &subst,
        pre_asserts,
        &reduced_goals,
    );
    plan.push(final_script);
    (plan, false)
}

#[allow(clippy::too_many_arguments)]
fn build_cut_plan_hard_capped(
    decl_order: &[String],
    decl_cmds: &HashMap<String, String>,
    macro_cmds: &HashMap<String, (String, OwnedSexp)>,
    def_order: &[String],
    defs: &HashMap<String, (OwnedSexp, OwnedSexp)>,
    pre_asserts: &[OwnedSexp],
    goal_asserts: &[OwnedSexp],
    cuts: &[CutLemma],
    wave_of_cut: &[usize],
    opts: CutPlanOptions,
) -> (Vec<String>, bool) {
    let lemma_budget = if opts.hard_max_cut_steps > 0 {
        opts.hard_max_cut_steps - 1
    } else {
        usize::MAX
    };
    let max_bytes = if opts.max_cut_plan_bytes > 0 {
        Some(opts.max_cut_plan_bytes)
    } else {
        None
    };

    // Group valid cuts by topological wave (sorted ascending by wave, then cut index).
    let mut wave_pairs_idx: Vec<(usize, usize)> = wave_of_cut
        .iter()
        .enumerate()
        .filter(|&(idx, _)| {
            defs.contains_key(cuts[idx].lhs.as_str()) && defs.contains_key(cuts[idx].rhs.as_str())
        })
        .map(|(idx, &w)| (w, idx))
        .collect();
    if wave_pairs_idx.is_empty() {
        return (Vec::new(), false);
    }
    wave_pairs_idx.sort_unstable();

    let mut raw_waves: Vec<Vec<usize>> = Vec::new();
    let mut cur_w = usize::MAX;
    for (w, idx) in wave_pairs_idx {
        if w != cur_w {
            raw_waves.push(Vec::new());
            cur_w = w;
        }
        raw_waves.last_mut().unwrap().push(idx);
    }

    // Dry-run syntactic classification (zero SMT-LIB2 string allocation) to identify semantic waves.
    let empty_bound: HashSet<&str> = HashSet::new();
    let mut dry_subst: HashMap<&str, &str> = HashMap::with_capacity(cuts.len());
    let mut semantic_wave_indices: Vec<usize> = Vec::new();
    for (w_idx, wave_cuts) in raw_waves.iter().enumerate() {
        let mut has_semantic = false;
        for &cidx in wave_cuts {
            let l = resolve_subst_ref(&dry_subst, cuts[cidx].lhs.as_str());
            let r = resolve_subst_ref(&dry_subst, cuts[cidx].rhs.as_str());
            if l == r {
                continue;
            }
            let (Some((_, bl)), Some((_, br))) = (defs.get(l), defs.get(r)) else {
                continue;
            };
            if !sexp_eq_mod_subst_ref(bl, br, &dry_subst, &empty_bound) {
                has_semantic = true;
            }
            dry_subst.insert(r, l);
        }
        if has_semantic {
            semantic_wave_indices.push(w_idx);
        }
    }

    if semantic_wave_indices.is_empty() {
        return (Vec::new(), false);
    }

    // Wave striding when semantic waves exceed `lemma_budget`: pick evenly spaced waves,
    // ALWAYS retaining the final semantic wave so the top-level miter frontier collapses cleanly.
    let mut strided = false;
    let keep_wave_set: HashSet<usize> = if semantic_wave_indices.len() > lemma_budget {
        strided = true;
        let s_len = semantic_wave_indices.len();
        let stride = s_len.div_ceil(lemma_budget);
        semantic_wave_indices
            .iter()
            .enumerate()
            .filter(|&(k, _)| (s_len - 1 - k) % stride == 0)
            .map(|(_, &w_idx)| w_idx)
            .collect()
    } else {
        semantic_wave_indices.iter().copied().collect()
    };

    // Phase 1: Real planning pass over selected waves (pure `&str` references, zero serialization).
    // Only proved cuts and true syntactic consequences enter `subst`, guaranteeing 100% soundness
    // and acceptance by zero-trust `cut_verify.py`.
    let can_abstract = pre_asserts.is_empty() && macro_cmds.is_empty();
    let mut subst: HashMap<&str, &str> = HashMap::with_capacity(cuts.len());
    let mut proved_reps: HashSet<&str> = HashSet::new();

    struct PlannedWave<'a> {
        syntactic_before: Vec<(&'a str, &'a str)>,
        pairs: Vec<(&'a str, &'a str, usize)>,
    }

    let mut planned_waves: Vec<PlannedWave<'_>> = Vec::with_capacity(keep_wave_set.len());
    let mut pending_syntactic: Vec<(&str, &str)> = Vec::new();

    for (w_idx, wave_cuts) in raw_waves.iter().enumerate() {
        if !keep_wave_set.contains(&w_idx) {
            // Unselected wave: apply ONLY free syntactic collapses modulo already-proved cuts.
            for &cidx in wave_cuts {
                let l = resolve_subst_ref(&subst, cuts[cidx].lhs.as_str());
                let r = resolve_subst_ref(&subst, cuts[cidx].rhs.as_str());
                if l == r {
                    continue;
                }
                let (Some((_, bl)), Some((_, br))) = (defs.get(l), defs.get(r)) else {
                    continue;
                };
                if sexp_eq_mod_subst_ref(bl, br, &subst, &empty_bound) {
                    subst.insert(r, l);
                    pending_syntactic.push((l, r));
                    if can_abstract && !is_range_narrowing_body(bl) {
                        proved_reps.insert(l);
                    }
                }
            }
            continue;
        }

        let mut active: Vec<(&str, &str, usize)> = Vec::new();
        let mut seen_r: HashSet<&str> = HashSet::new();
        for &cidx in wave_cuts {
            let l = resolve_subst_ref(&subst, cuts[cidx].lhs.as_str());
            let r = resolve_subst_ref(&subst, cuts[cidx].rhs.as_str());
            if l == r {
                continue;
            }
            let (Some((_, bl)), Some((_, br))) = (defs.get(l), defs.get(r)) else {
                continue;
            };
            if sexp_eq_mod_subst_ref(bl, br, &subst, &empty_bound) {
                subst.insert(r, l);
                pending_syntactic.push((l, r));
                if can_abstract && !is_range_narrowing_body(bl) {
                    proved_reps.insert(l);
                }
                continue;
            }
            if seen_r.insert(r) {
                active.push((l, r, cuts[cidx].width));
            }
        }

        if !active.is_empty() {
            let syn_before = std::mem::take(&mut pending_syntactic);
            for &(l, r, _) in &active {
                let rep = resolve_subst_ref(&subst, l);
                subst.insert(r, rep);
                if can_abstract {
                    if let Some((_, body)) = defs.get(rep) {
                        if !is_range_narrowing_body(body) {
                            proved_reps.insert(rep);
                        }
                    }
                }
            }
            planned_waves.push(PlannedWave {
                syntactic_before: syn_before,
                pairs: active,
            });
        }
    }

    if planned_waves.is_empty() {
        return (Vec::new(), strided);
    }

    // Compute per-wave step quotas strictly satisfying `sum(quotas) <= lemma_budget`.
    let total_wide_kept: usize = planned_waves
        .iter()
        .flat_map(|w| w.pairs.iter())
        .filter(|&&(_, _, width)| width > 16)
        .count();
    let mut wide_grp = opts.coalesce_lane_group.max(1);
    if opts.coalesce_max_steps > 0 && total_wide_kept > opts.coalesce_max_steps {
        wide_grp = wide_grp.max(total_wide_kept.div_ceil(opts.coalesce_max_steps));
    }
    const NARROW_GRP: usize = 8;

    let mut pref_quotas: Vec<usize> = Vec::with_capacity(planned_waves.len());
    for w in &planned_waves {
        let n_wide = w.pairs.iter().filter(|&&(_, _, wd)| wd > 16).count();
        let n_narrow = w.pairs.len() - n_wide;
        let p = (n_wide.div_ceil(wide_grp) + n_narrow.div_ceil(NARROW_GRP))
            .max(1)
            .min(w.pairs.len());
        pref_quotas.push(p);
    }

    let total_pref: usize = pref_quotas.iter().sum();
    let quotas: Vec<usize> = if total_pref <= lemma_budget {
        pref_quotas.clone()
    } else {
        // Weight waves by arithmetic heaviness (bvmul/bvdiv > bvadd/bvsub > cmp/ite > bitwise)
        // so extra step slots split multiplier/adder waves before trivial rotate/bitwise waves.
        let wave_weights: Vec<usize> = planned_waves
            .iter()
            .map(|w| {
                w.pairs
                    .iter()
                    .map(|&(l, r, _)| {
                        let wl = defs.get(l).map_or(1, |(_, b)| expr_arith_weight(b));
                        let wr = defs.get(r).map_or(1, |(_, b)| expr_arith_weight(b));
                        wl.max(wr)
                    })
                    .max()
                    .unwrap_or(1)
            })
            .collect();
        let mut q = vec![1usize; planned_waves.len()];
        let mut rem = lemma_budget.saturating_sub(planned_waves.len());
        while rem > 0 {
            let mut best_w: Option<usize> = None;
            let mut best_key: (usize, usize) = (0, 0);
            for (idx, w) in planned_waves.iter().enumerate() {
                if q[idx] >= pref_quotas[idx] || q[idx] >= w.pairs.len() {
                    continue;
                }
                let max_chunk = w.pairs.len().div_ceil(q[idx]);
                let max_wd = w.pairs.iter().map(|&(_, _, wd)| wd).max().unwrap_or(0);
                let key = (max_chunk.saturating_mul(wave_weights[idx]), max_wd);
                if best_w.is_none() || key > best_key {
                    best_w = Some(idx);
                    best_key = key;
                }
            }
            let Some(chosen) = best_w else {
                break;
            };
            q[chosen] += 1;
            rem -= 1;
        }
        q
    };

    // Phase 2: Byte-budgeted SMT-LIB2 serialization.
    // Serialize the final reduced goal FIRST so queries whose residual goal alone blows the
    // byte budget abort in ~1-2 ms without formatting any lemma steps!
    let (final_abs, final_keep) = if can_abstract && !proved_reps.is_empty() {
        if let Some(goal_pairs) = extract_goal_comparison_pairs(goal_asserts, defs) {
            let mut keep: HashSet<&str> = HashSet::new();
            if refine_unabstracted_for_pairs(
                &goal_pairs,
                defs,
                &subst,
                &proved_reps,
                &mut keep,
            ) {
                (Some(&proved_reps), keep)
            } else {
                (None, HashSet::new())
            }
        } else {
            (None, HashSet::new())
        }
    } else {
        (None, HashSet::new())
    };
    let Some(final_script) = emit_minimal_smt2_budgeted(
        decl_order,
        decl_cmds,
        macro_cmds,
        def_order,
        defs,
        &subst,
        final_abs,
        &final_keep,
        pre_asserts,
        goal_asserts,
        max_bytes,
    ) else {
        return (Vec::new(), true);
    };
    let mut used_bytes = final_script.len();

    let total_steps_est: usize = quotas.iter().sum::<usize>() + 1;
    let mut plan: Vec<String> = Vec::with_capacity(total_steps_est);
    let mut replay_subst: HashMap<&str, &str> = HashMap::with_capacity(cuts.len());
    let mut replay_proved: HashSet<&str> = HashSet::new();
    let mut keep_expanded: HashSet<&str> = HashSet::new();

    for (w_idx, w) in planned_waves.iter().enumerate() {
        for &(l, r) in &w.syntactic_before {
            let rep = resolve_subst_ref(&replay_subst, l);
            replay_subst.insert(r, rep);
            if can_abstract {
                if let Some((_, body)) = defs.get(rep) {
                    if !is_range_narrowing_body(body) {
                        replay_proved.insert(rep);
                    }
                }
            }
        }

        let quota = quotas[w_idx].max(1);
        let mut chunks: Vec<Vec<(&str, &str)>> = Vec::with_capacity(quota);
        if quota == pref_quotas[w_idx] {
            // Preserve clean wide/narrow separation when wave fits natural grouping.
            let wide: Vec<(&str, &str)> = w
                .pairs
                .iter()
                .filter(|&&(_, _, wd)| wd > 16)
                .map(|&(l, r, _)| (l, r))
                .collect();
            let narrow: Vec<(&str, &str)> = w
                .pairs
                .iter()
                .filter(|&&(_, _, wd)| wd <= 16)
                .map(|&(l, r, _)| (l, r))
                .collect();
            for ch in wide.chunks(wide_grp) {
                chunks.push(ch.to_vec());
            }
            for ch in narrow.chunks(NARROW_GRP) {
                chunks.push(ch.to_vec());
            }
        } else {
            let chunk_sz = w.pairs.len().div_ceil(quota);
            for ch in w.pairs.chunks(chunk_sz) {
                chunks.push(ch.iter().map(|&(l, r, _)| (l, r)).collect());
            }
        }

        for batch in chunks {
            if batch.is_empty() {
                continue;
            }
            let rem_bytes = max_bytes.map(|lim| lim.saturating_sub(used_bytes));
            if rem_bytes == Some(0) {
                return (Vec::new(), true);
            }

            keep_expanded.clear();
            let mut batch_goals: Vec<OwnedSexp> = Vec::with_capacity(batch.len());
            for &(l, r) in &batch {
                keep_expanded.insert(l);
                keep_expanded.insert(r);
                batch_goals.push(OwnedSexp::List(vec![
                    OwnedSexp::Atom("distinct".to_string()),
                    sym_to_owned_sexp(l),
                    sym_to_owned_sexp(r),
                ]));
            }
            let combined_goal = if batch_goals.len() == 1 {
                batch_goals.pop().unwrap()
            } else {
                let mut or_items = Vec::with_capacity(batch_goals.len() + 1);
                or_items.push(OwnedSexp::Atom("or".to_string()));
                or_items.append(&mut batch_goals);
                OwnedSexp::List(or_items)
            };

            let abs_now = if can_abstract && !replay_proved.is_empty() {
                let pair_sexps: Vec<(OwnedSexp, OwnedSexp)> = batch
                    .iter()
                    .map(|&(l, r)| (sym_to_owned_sexp(l), sym_to_owned_sexp(r)))
                    .collect();
                let pair_refs: Vec<(&OwnedSexp, &OwnedSexp)> =
                    pair_sexps.iter().map(|(a, b)| (a, b)).collect();
                if refine_unabstracted_for_pairs(
                    &pair_refs,
                    defs,
                    &replay_subst,
                    &replay_proved,
                    &mut keep_expanded,
                ) {
                    Some(&replay_proved)
                } else {
                    None
                }
            } else {
                None
            };
            let Some(script) = emit_minimal_smt2_budgeted(
                decl_order,
                decl_cmds,
                macro_cmds,
                def_order,
                defs,
                &replay_subst,
                abs_now,
                &keep_expanded,
                pre_asserts,
                &[combined_goal],
                rem_bytes,
            ) else {
                return (Vec::new(), true);
            };
            used_bytes += script.len();
            plan.push(script);

            for &(l, r) in &batch {
                let rep = resolve_subst_ref(&replay_subst, l);
                replay_subst.insert(r, rep);
                if can_abstract {
                    if let Some((_, body)) = defs.get(rep) {
                        if !is_range_narrowing_body(body) {
                            replay_proved.insert(rep);
                        }
                    }
                }
            }
        }
    }

    plan.push(final_script);
    (plan, strided)
}

fn owned_sym(s: &OwnedSexp) -> Option<&str> {
    match s {
        OwnedSexp::Atom(a) | OwnedSexp::Quoted(a) => Some(a.as_str()),
        OwnedSexp::List(_) => None,
    }
}

fn is_bare_smt2_sym(s: &str) -> bool {
    !s.is_empty()
        && !s.as_bytes()[0].is_ascii_digit()
        && s.bytes().all(|b| {
            b.is_ascii_alphanumeric()
                || matches!(
                    b,
                    b'_' | b'-' | b'.' | b'+' | b'*' | b'/' | b'~' | b'!' | b'@' | b'$'
                        | b'%' | b'^' | b'&' | b'<' | b'>' | b'=' | b'?'
                )
        })
}

pub(crate) fn sym_to_owned_sexp(s: &str) -> OwnedSexp {
    if is_bare_smt2_sym(s) {
        OwnedSexp::Atom(s.to_string())
    } else {
        OwnedSexp::Quoted(s.to_string())
    }
}

fn write_smt2_sym(s: &str, out: &mut String) {
    if is_bare_smt2_sym(s) {
        out.push_str(s);
    } else {
        out.push('|');
        out.push_str(s);
        out.push('|');
    }
}

pub(crate) fn owned_sexp_to_smt2(s: &OwnedSexp) -> String {
    let mut out = String::new();
    write_owned_sexp(s, &mut out);
    out
}

fn write_owned_sexp(s: &OwnedSexp, out: &mut String) {
    match s {
        OwnedSexp::Atom(a) => out.push_str(a),
        OwnedSexp::Quoted(q) => {
            out.push('|');
            out.push_str(q);
            out.push('|');
        }
        OwnedSexp::List(v) => {
            out.push('(');
            for (i, item) in v.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                write_owned_sexp(item, out);
            }
            out.push(')');
        }
    }
}

fn resolve_subst<'a>(subst: &'a HashMap<String, String>, mut name: &'a str) -> &'a str {
    while let Some(next) = subst.get(name) {
        if next.as_str() == name {
            break;
        }
        name = next.as_str();
    }
    name
}

fn resolve_subst_ref<'a, 'b>(subst: &HashMap<&'a str, &'a str>, mut name: &'b str) -> &'b str
where
    'a: 'b,
{
    while let Some(&next) = subst.get(name) {
        if next == name {
            break;
        }
        name = next;
    }
    name
}

fn sexp_eq_mod_subst_owned(
    a: &OwnedSexp,
    b: &OwnedSexp,
    subst: &HashMap<String, String>,
    bound: &HashSet<&str>,
) -> bool {
    match (a, b) {
        (
            OwnedSexp::Atom(sa) | OwnedSexp::Quoted(sa),
            OwnedSexp::Atom(sb) | OwnedSexp::Quoted(sb),
        ) => {
            let ra = if bound.contains(sa.as_str()) {
                sa.as_str()
            } else {
                resolve_subst(subst, sa.as_str())
            };
            let rb = if bound.contains(sb.as_str()) {
                sb.as_str()
            } else {
                resolve_subst(subst, sb.as_str())
            };
            ra == rb
        }
        (OwnedSexp::List(va), OwnedSexp::List(vb)) => {
            if va.len() != vb.len() {
                return false;
            }
            if va.len() == 3
                && owned_sym(&va[0]) == Some("let")
                && owned_sym(&vb[0]) == Some("let")
            {
                if let (OwnedSexp::List(ba), OwnedSexp::List(bb)) = (&va[1], &vb[1]) {
                    if ba.len() != bb.len() {
                        return false;
                    }
                    let mut inner = bound.clone();
                    for (p1, p2) in ba.iter().zip(bb.iter()) {
                        if let (OwnedSexp::List(k1), OwnedSexp::List(k2)) = (p1, p2) {
                            if k1.len() == 2 && k2.len() == 2 {
                                let n1 = owned_sym(&k1[0]);
                                let n2 = owned_sym(&k2[0]);
                                if n1 != n2 || !sexp_eq_mod_subst_owned(&k1[1], &k2[1], subst, bound) {
                                    return false;
                                }
                                if let Some(vn) = n1 {
                                    inner.insert(vn);
                                }
                                continue;
                            }
                        }
                        if !sexp_eq_mod_subst_owned(p1, p2, subst, bound) {
                            return false;
                        }
                    }
                    return sexp_eq_mod_subst_owned(&va[2], &vb[2], subst, &inner);
                }
            }
            va.iter()
                .zip(vb.iter())
                .all(|(x, y)| sexp_eq_mod_subst_owned(x, y, subst, bound))
        }
        _ => false,
    }
}

fn sexp_eq_mod_subst_ref<'a>(
    a: &'a OwnedSexp,
    b: &'a OwnedSexp,
    subst: &HashMap<&'a str, &'a str>,
    bound: &HashSet<&'a str>,
) -> bool {
    match (a, b) {
        (
            OwnedSexp::Atom(sa) | OwnedSexp::Quoted(sa),
            OwnedSexp::Atom(sb) | OwnedSexp::Quoted(sb),
        ) => {
            let ra = if bound.contains(sa.as_str()) {
                sa.as_str()
            } else {
                resolve_subst_ref(subst, sa.as_str())
            };
            let rb = if bound.contains(sb.as_str()) {
                sb.as_str()
            } else {
                resolve_subst_ref(subst, sb.as_str())
            };
            ra == rb
        }
        (OwnedSexp::List(va), OwnedSexp::List(vb)) => {
            if va.len() != vb.len() {
                return false;
            }
            if va.len() == 3
                && owned_sym(&va[0]) == Some("let")
                && owned_sym(&vb[0]) == Some("let")
            {
                if let (OwnedSexp::List(ba), OwnedSexp::List(bb)) = (&va[1], &vb[1]) {
                    if ba.len() != bb.len() {
                        return false;
                    }
                    let mut inner = bound.clone();
                    for (p1, p2) in ba.iter().zip(bb.iter()) {
                        if let (OwnedSexp::List(k1), OwnedSexp::List(k2)) = (p1, p2) {
                            if k1.len() == 2 && k2.len() == 2 {
                                let n1 = owned_sym(&k1[0]);
                                let n2 = owned_sym(&k2[0]);
                                if n1 != n2 || !sexp_eq_mod_subst_ref(&k1[1], &k2[1], subst, bound) {
                                    return false;
                                }
                                if let Some(vn) = n1 {
                                    inner.insert(vn);
                                }
                                continue;
                            }
                        }
                        if !sexp_eq_mod_subst_ref(p1, p2, subst, bound) {
                            return false;
                        }
                    }
                    return sexp_eq_mod_subst_ref(&va[2], &vb[2], subst, &inner);
                }
            }
            va.iter()
                .zip(vb.iter())
                .all(|(x, y)| sexp_eq_mod_subst_ref(x, y, subst, bound))
        }
        _ => false,
    }
}

fn is_bv_lit_sexp(s: &OwnedSexp) -> bool {
    match s {
        OwnedSexp::Atom(a) => a.starts_with("#x") || a.starts_with("#b"),
        OwnedSexp::List(v) if v.len() == 3 => {
            owned_sym(&v[0]) == Some("_")
                && owned_sym(&v[1]).is_some_and(|op| {
                    op.starts_with("bv")
                        && op.len() > 2
                        && op[2..].bytes().all(|b| b.is_ascii_digit())
                })
                && owned_sym(&v[2])
                    .is_some_and(|w| !w.is_empty() && w.bytes().all(|b| b.is_ascii_digit()))
        }
        _ => false,
    }
}

/// Heuristic SAT-heaviness weight of a `define-fun` body (checked up to depth 2) used by
/// `build_cut_plan_hard_capped` to prioritize splitting multiplier/adder waves over pure bitwise waves.
fn expr_arith_weight(body: &OwnedSexp) -> usize {
    fn visit(node: &OwnedSexp, depth: usize) -> usize {
        let OwnedSexp::List(v) = node else {
            return 1;
        };
        let Some(first) = v.first() else {
            return 1;
        };
        let mut w = match owned_sym(first) {
            Some("bvmul" | "bvudiv" | "bvurem" | "bvsdiv" | "bvsrem" | "bvsmod") => 4,
            Some("bvadd" | "bvsub") => 3,
            Some("bvult" | "bvule" | "bvugt" | "bvuge" | "bvslt" | "bvsle" | "bvsgt" | "bvsge" | "ite") => 2,
            _ => 1,
        };
        if depth > 0 && w < 4 {
            for child in &v[1..] {
                w = w.max(visit(child, depth - 1));
                if w == 4 {
                    break;
                }
            }
        }
        w
    }
    visit(body, 2)
}

/// Extract `(lhs, rhs)` pairs from `(distinct a b)` / `(not (= a b))` goal assertions
/// (unwrapping a single named boolean `define-fun` wrapper if present). Returns `None` if any
/// goal is single-sided (e.g. comparing against a constant literal) so frontier abstraction is
/// never applied to single-sided assertions.
fn extract_goal_comparison_pairs<'a>(
    goals: &'a [OwnedSexp],
    defs: &'a HashMap<String, (OwnedSexp, OwnedSexp)>,
) -> Option<Vec<(&'a OwnedSexp, &'a OwnedSexp)>> {
    if goals.is_empty() {
        return None;
    }
    let mut pairs = Vec::with_capacity(goals.len());
    for g in goals {
        let expr = match g {
            OwnedSexp::Atom(s) | OwnedSexp::Quoted(s) => {
                if let Some((_, body)) = defs.get(s.as_str()) {
                    body
                } else {
                    return None;
                }
            }
            other => other,
        };
        let OwnedSexp::List(v) = expr else {
            return None;
        };
        let (a, b) = match v.first().and_then(owned_sym) {
            Some("distinct") if v.len() == 3 => (&v[1], &v[2]),
            Some("not") if v.len() == 2 => {
                if let OwnedSexp::List(iv) = &v[1] {
                    if iv.first().and_then(owned_sym) == Some("=") && iv.len() == 3 {
                        (&iv[1], &iv[2])
                    } else {
                        return None;
                    }
                } else {
                    return None;
                }
            }
            _ => return None,
        };
        if is_bv_lit_sexp(a) || is_bv_lit_sexp(b) {
            return None;
        }
        pairs.push((a, b));
    }
    Some(pairs)
}

/// Collect `proved_reps` symbols reached on the boundary of `root`'s COI modulo `subst`,
/// expanding any symbol in `keep_expanded` and stopping at symbols in `proved_reps \ keep_expanded`.
fn collect_frontier_hits<'a, 'g>(
    root: &'g OwnedSexp,
    defs: &'a HashMap<String, (OwnedSexp, OwnedSexp)>,
    subst: &HashMap<&'a str, &'a str>,
    proved_reps: &HashSet<&'a str>,
    keep_expanded: &HashSet<&'a str>,
    hits_out: &mut HashSet<&'a str>,
) where
    'a: 'g,
{
    hits_out.clear();
    let empty_bound: HashSet<&'g str> = HashSet::new();
    let mut worklist: Vec<&'g str> = Vec::with_capacity(32);
    collect_free_syms_subst_ref(root, subst, &empty_bound, &mut worklist);
    let mut visited: HashSet<&'g str> = HashSet::new();
    while let Some(sym) = worklist.pop() {
        if !visited.insert(sym) {
            continue;
        }
        if let Some(&canon) = proved_reps.get(sym) {
            if !keep_expanded.contains(canon) {
                hits_out.insert(canon);
                continue;
            }
        }
        if let Some((_, body)) = defs.get(sym) {
            collect_free_syms_subst_ref(body, subst, &empty_bound, &mut worklist);
        }
    }
}

/// Unabstract any `proved_reps` symbol that appears on only ONE side of any `(lhs, rhs)` pair
/// (e.g. a one-sided syntactic CSE duplicate like `(bvand b m)`), preventing false-SAT
/// over-abstraction while preserving O(1)-depth abstraction for all true cross-side cut frontiers.
/// Returns `true` if refinement converged within 4 passes; `false` falls back to concrete expansion.
fn refine_unabstracted_for_pairs<'a, 'g>(
    pairs: &[(&'g OwnedSexp, &'g OwnedSexp)],
    defs: &'a HashMap<String, (OwnedSexp, OwnedSexp)>,
    subst: &HashMap<&'a str, &'a str>,
    proved_reps: &HashSet<&'a str>,
    keep_expanded: &mut HashSet<&'a str>,
) -> bool
where
    'a: 'g,
{
    let mut hit_l: HashSet<&'a str> = HashSet::new();
    let mut hit_r: HashSet<&'a str> = HashSet::new();
    for _ in 0..4 {
        let mut changed = false;
        for &(lhs, rhs) in pairs {
            collect_frontier_hits(lhs, defs, subst, proved_reps, keep_expanded, &mut hit_l);
            collect_frontier_hits(rhs, defs, subst, proved_reps, keep_expanded, &mut hit_r);
            for &sym in hit_l.symmetric_difference(&hit_r) {
                if keep_expanded.insert(sym) {
                    changed = true;
                }
            }
        }
        if !changed {
            return true;
        }
    }
    false
}

/// Conservative check for range-narrowing expressions whose narrowed value domain downstream
/// lemmas may depend on (`zero_extend`, `sign_extend`, `bvand` with constant mask, constant shifts).
fn is_range_narrowing_body(body: &OwnedSexp) -> bool {
    let OwnedSexp::List(v) = body else {
        return false;
    };
    let Some(first) = v.first() else {
        return false;
    };
    if let OwnedSexp::List(idx_op) = first {
        if idx_op.len() >= 3 && owned_sym(&idx_op[0]) == Some("_") {
            if matches!(owned_sym(&idx_op[1]), Some("zero_extend" | "sign_extend")) {
                return true;
            }
        }
    }
    match owned_sym(first) {
        Some("bvand") if v.len() == 3 => is_bv_lit_sexp(&v[1]) || is_bv_lit_sexp(&v[2]),
        Some("bvlshr" | "bvashr" | "bvshl") if v.len() == 3 => is_bv_lit_sexp(&v[2]),
        _ => false,
    }
}

fn collect_free_syms_subst_ref<'a, 'b>(
    node: &'b OwnedSexp,
    subst: &HashMap<&'a str, &'a str>,
    bound: &HashSet<&'b str>,
    out: &mut Vec<&'b str>,
) where
    'a: 'b,
{
    match node {
        OwnedSexp::Atom(s) | OwnedSexp::Quoted(s) => {
            if !bound.contains(s.as_str()) {
                out.push(resolve_subst_ref(subst, s.as_str()));
            }
        }
        OwnedSexp::List(items) => {
            if items.len() == 3 && owned_sym(&items[0]) == Some("let") {
                if let OwnedSexp::List(bindings) = &items[1] {
                    let mut inner_bound = bound.clone();
                    for b in bindings {
                        if let OwnedSexp::List(pair) = b {
                            if pair.len() == 2 {
                                collect_free_syms_subst_ref(&pair[1], subst, bound, out);
                                if let Some(vn) = owned_sym(&pair[0]) {
                                    inner_bound.insert(vn);
                                }
                                continue;
                            }
                        }
                        collect_free_syms_subst_ref(b, subst, bound, out);
                    }
                    collect_free_syms_subst_ref(&items[2], subst, &inner_bound, out);
                    return;
                }
            }
            for item in items {
                collect_free_syms_subst_ref(item, subst, bound, out);
            }
        }
    }
}

fn write_owned_sexp_subst_ref<'a, 'b>(
    node: &'b OwnedSexp,
    subst: &HashMap<&'a str, &'a str>,
    bound: &HashSet<&'b str>,
    out: &mut String,
) where
    'a: 'b,
{
    match node {
        OwnedSexp::Atom(s) => {
            if bound.contains(s.as_str()) {
                out.push_str(s);
            } else {
                let r = resolve_subst_ref(subst, s.as_str());
                if r == s.as_str() {
                    out.push_str(s);
                } else {
                    write_smt2_sym(r, out);
                }
            }
        }
        OwnedSexp::Quoted(s) => {
            if bound.contains(s.as_str()) {
                out.push('|');
                out.push_str(s);
                out.push('|');
            } else {
                let r = resolve_subst_ref(subst, s.as_str());
                write_smt2_sym(r, out);
            }
        }
        OwnedSexp::List(items) => {
            if items.len() == 3 && owned_sym(&items[0]) == Some("let") {
                if let OwnedSexp::List(bindings) = &items[1] {
                    let mut inner_bound = bound.clone();
                    out.push_str("(let (");
                    for (i, b) in bindings.iter().enumerate() {
                        if i > 0 {
                            out.push(' ');
                        }
                        if let OwnedSexp::List(pair) = b {
                            if pair.len() == 2 {
                                out.push('(');
                                write_owned_sexp(&pair[0], out);
                                out.push(' ');
                                write_owned_sexp_subst_ref(&pair[1], subst, bound, out);
                                out.push(')');
                                if let Some(vn) = owned_sym(&pair[0]) {
                                    inner_bound.insert(vn);
                                }
                                continue;
                            }
                        }
                        write_owned_sexp_subst_ref(b, subst, bound, out);
                    }
                    out.push_str(") ");
                    write_owned_sexp_subst_ref(&items[2], subst, &inner_bound, out);
                    out.push(')');
                    return;
                }
            }
            out.push('(');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                write_owned_sexp_subst_ref(item, subst, bound, out);
            }
            out.push(')');
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_minimal_smt2_budgeted<'a, 'g>(
    decl_order: &'a [String],
    decl_cmds: &'a HashMap<String, String>,
    macro_cmds: &'a HashMap<String, (String, OwnedSexp)>,
    def_order: &'a [String],
    defs: &'a HashMap<String, (OwnedSexp, OwnedSexp)>,
    subst: &HashMap<&'a str, &'a str>,
    abstract_reps: Option<&HashSet<&'a str>>,
    keep_expanded: &HashSet<&'a str>,
    pre_asserts: &'a [OwnedSexp],
    goals: &'g [OwnedSexp],
    max_bytes: Option<usize>,
) -> Option<String>
where
    'a: 'g,
{
    let empty_bound: HashSet<&'g str> = HashSet::new();
    let mut worklist: Vec<&'g str> = Vec::with_capacity(64);
    for g in goals {
        collect_free_syms_subst_ref(g, subst, &empty_bound, &mut worklist);
    }
    for p in pre_asserts {
        collect_free_syms_subst_ref(p, subst, &empty_bound, &mut worklist);
    }

    let mut live_decls: HashSet<&'g str> = HashSet::new();
    let mut live_abs_decls: HashSet<&'g str> = HashSet::new();
    let mut live_macros: HashSet<&'g str> = HashSet::new();
    let mut live_defs: HashSet<&'g str> = HashSet::new();

    while let Some(sym) = worklist.pop() {
        if decl_cmds.contains_key(sym) {
            live_decls.insert(sym);
            continue;
        }
        if let Some((_, mbody)) = macro_cmds.get(sym) {
            if live_macros.insert(sym) {
                collect_free_syms_subst_ref(mbody, subst, &empty_bound, &mut worklist);
            }
            continue;
        }
        if let Some((_, body)) = defs.get(sym) {
            if abstract_reps.is_some_and(|abs| abs.contains(sym)) && !keep_expanded.contains(sym) {
                live_abs_decls.insert(sym);
                continue;
            }
            if live_defs.insert(sym) {
                if let Some(lim) = max_bytes {
                    // Lower bound: every `(define-fun x () Bool ...)\n` is >= 24 bytes.
                    if live_defs.len().saturating_mul(24) > lim {
                        return None;
                    }
                }
                collect_free_syms_subst_ref(body, subst, &empty_bound, &mut worklist);
            }
        }
    }

    let est_cap = (live_defs.len() * 64 + live_decls.len() * 48 + 128)
        .min(max_bytes.unwrap_or(usize::MAX).saturating_add(128));
    let mut out = String::with_capacity(est_cap);
    out.push_str("(set-logic QF_BV)\n");
    if max_bytes.is_some_and(|lim| out.len() > lim) {
        return None;
    }

    for d in decl_order {
        if live_decls.contains(d.as_str()) {
            out.push_str(&decl_cmds[d]);
            out.push('\n');
            if max_bytes.is_some_and(|lim| out.len() > lim) {
                return None;
            }
        }
    }
    for name in def_order {
        if live_abs_decls.contains(name.as_str()) {
            let (sort, _) = &defs[name];
            out.push_str("(declare-fun ");
            write_smt2_sym(name, &mut out);
            out.push_str(" () ");
            write_owned_sexp(sort, &mut out);
            out.push_str(")\n");
            if max_bytes.is_some_and(|lim| out.len() > lim) {
                return None;
            }
        }
    }
    for (mname, (mcmd, _)) in macro_cmds {
        if live_macros.contains(mname.as_str()) {
            out.push_str(mcmd);
            out.push('\n');
            if max_bytes.is_some_and(|lim| out.len() > lim) {
                return None;
            }
        }
    }
    for name in def_order {
        if live_defs.contains(name.as_str()) {
            let (sort, body) = &defs[name];
            out.push_str("(define-fun ");
            write_smt2_sym(name, &mut out);
            out.push_str(" () ");
            write_owned_sexp(sort, &mut out);
            out.push(' ');
            write_owned_sexp_subst_ref(body, subst, &empty_bound, &mut out);
            out.push_str(")\n");
            if max_bytes.is_some_and(|lim| out.len() > lim) {
                return None;
            }
        }
    }
    for p in pre_asserts {
        out.push_str("(assert ");
        write_owned_sexp_subst_ref(p, subst, &empty_bound, &mut out);
        out.push_str(")\n");
        if max_bytes.is_some_and(|lim| out.len() > lim) {
            return None;
        }
    }
    for g in goals {
        out.push_str("(assert ");
        write_owned_sexp_subst_ref(g, subst, &empty_bound, &mut out);
        out.push_str(")\n");
        if max_bytes.is_some_and(|lim| out.len() > lim) {
            return None;
        }
    }
    out.push_str("(check-sat)\n");
    if max_bytes.is_some_and(|lim| out.len() > lim) {
        return None;
    }
    Some(out)
}

fn subst_owned(
    node: &OwnedSexp,
    subst: &HashMap<String, String>,
    bound: &HashSet<&str>,
) -> OwnedSexp {
    match node {
        OwnedSexp::Atom(s) | OwnedSexp::Quoted(s) => {
            if bound.contains(s.as_str()) {
                node.clone()
            } else {
                let r = resolve_subst(subst, s.as_str());
                if r == s.as_str() {
                    node.clone()
                } else {
                    sym_to_owned_sexp(r)
                }
            }
        }
        OwnedSexp::List(items) => {
            if items.len() == 3 && owned_sym(&items[0]) == Some("let") {
                if let OwnedSexp::List(bindings) = &items[1] {
                    let mut new_binds = Vec::with_capacity(bindings.len());
                    let mut inner_bound = bound.clone();
                    for b in bindings {
                        if let OwnedSexp::List(pair) = b {
                            if pair.len() == 2 {
                                let new_rhs = subst_owned(&pair[1], subst, bound);
                                if let Some(vname) = owned_sym(&pair[0]) {
                                    inner_bound.insert(vname);
                                }
                                new_binds.push(OwnedSexp::List(vec![pair[0].clone(), new_rhs]));
                                continue;
                            }
                        }
                        new_binds.push(subst_owned(b, subst, bound));
                    }
                    let new_body = subst_owned(&items[2], subst, &inner_bound);
                    return OwnedSexp::List(vec![
                        items[0].clone(),
                        OwnedSexp::List(new_binds),
                        new_body,
                    ]);
                }
            }
            OwnedSexp::List(
                items
                    .iter()
                    .map(|c| subst_owned(c, subst, bound))
                    .collect(),
            )
        }
    }
}

fn collect_owned_syms<'a>(node: &'a OwnedSexp, out: &mut Vec<&'a str>) {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        match cur {
            OwnedSexp::Atom(s) | OwnedSexp::Quoted(s) => out.push(s.as_str()),
            OwnedSexp::List(v) => {
                for item in v {
                    stack.push(item);
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_minimal_smt2(
    decl_order: &[String],
    decl_cmds: &HashMap<String, String>,
    macro_cmds: &HashMap<String, (String, OwnedSexp)>,
    def_order: &[String],
    defs: &HashMap<String, (OwnedSexp, OwnedSexp)>,
    subst: &HashMap<String, String>,
    pre_asserts: &[OwnedSexp],
    goals: &[OwnedSexp],
) -> String {
    let empty_bound: HashSet<&str> = HashSet::new();
    let rew_pre: Vec<OwnedSexp> = pre_asserts
        .iter()
        .map(|p| subst_owned(p, subst, &empty_bound))
        .collect();

    // Compute minimal rewritten bodies on demand via backward reachability.
    let mut rew_cache: HashMap<String, OwnedSexp> = HashMap::new();
    let mut worklist: Vec<String> = Vec::new();
    let mut seed_syms = Vec::new();
    for g in goals {
        collect_owned_syms(g, &mut seed_syms);
    }
    for p in &rew_pre {
        collect_owned_syms(p, &mut seed_syms);
    }
    for s in seed_syms {
        worklist.push(s.to_string());
    }

    let mut live_decls: HashSet<String> = HashSet::new();
    let mut live_macros: HashSet<String> = HashSet::new();
    let mut live_defs: HashSet<String> = HashSet::new();

    while let Some(sym) = worklist.pop() {
        if decl_cmds.contains_key(&sym) {
            live_decls.insert(sym);
            continue;
        }
        if let Some((_, mbody)) = macro_cmds.get(&sym) {
            if live_macros.insert(sym) {
                let mut syms = Vec::new();
                collect_owned_syms(mbody, &mut syms);
                for s in syms {
                    worklist.push(s.to_string());
                }
            }
            continue;
        }
        if let Some((_, body)) = defs.get(&sym) {
            if live_defs.insert(sym.clone()) {
                let rew = subst_owned(body, subst, &empty_bound);
                let mut syms = Vec::new();
                collect_owned_syms(&rew, &mut syms);
                for s in syms {
                    worklist.push(s.to_string());
                }
                rew_cache.insert(sym, rew);
            }
        }
    }

    let mut out = String::from("(set-logic QF_BV)\n");
    for d in decl_order {
        if live_decls.contains(d) {
            out.push_str(&decl_cmds[d]);
            out.push('\n');
        }
    }
    for (mname, (mcmd, _)) in macro_cmds {
        if live_macros.contains(mname) {
            out.push_str(mcmd);
            out.push('\n');
        }
    }
    for name in def_order {
        if live_defs.contains(name) {
            let (sort, _) = &defs[name];
            let rew = &rew_cache[name];
            out.push_str("(define-fun ");
            write_owned_sexp(&sym_to_owned_sexp(name), &mut out);
            out.push_str(" () ");
            write_owned_sexp(sort, &mut out);
            out.push(' ');
            write_owned_sexp(rew, &mut out);
            out.push_str(")\n");
        }
    }
    for p in &rew_pre {
        out.push_str("(assert ");
        write_owned_sexp(p, &mut out);
        out.push_str(")\n");
    }
    for g in goals {
        out.push_str("(assert ");
        write_owned_sexp(g, &mut out);
        out.push_str(")\n");
    }
    out.push_str("(check-sat)\n");
    out
}

pub(crate) fn unsupported_result(
    t0: Instant,
    ctx: &Smt2Ctx,
    dead_defs_sliced: usize,
    reason: String,
) -> Smt2SolveResult {
    Smt2SolveResult {
        status: SolveStatus::Unknown,
        elapsed_us: t0.elapsed().as_micros(),
        model: BTreeMap::new(),
        fraig_merges: 0,
        fraig_const_merges: 0,
        fraig_sat_checks: 0,
        aig_nodes: ctx.solver.circuit.num_nodes(),
        dead_defs_sliced,
        cuts: Vec::new(),
        cut_plan: Vec::new(),
        cut_plan_capped: false,
        reason: Some(reason),
    }
}

// ---------------------------------------------------------------------------
// Incremental Persistent SMT-LIB2 Session (`push` / `pop` / `check_batch`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct SessionCheckResult {
    pub status: SolveStatus,
    pub elapsed_us: u128,
    pub model: BTreeMap<String, ModelVal>,
    pub reason: Option<String>,
}

struct SessionFrame {
    act_lit: Lit,
    saved_globals: Vec<(String, Option<TermVal>)>,
    saved_declared_len: usize,
    saved_macros: Vec<(String, Option<MacroDef>)>,
    saved_ufs: Vec<(String, Option<UfSig>)>,
    saved_ack_sites_len: usize,
    saved_unsupported: Option<String>,
    trivially_unsat: bool,
}

/// Persistent incremental `QF_BV` / bounded `QF_AUFBV` session that parses and bit-blasts
/// a shared base DAG once and serves hundreds/thousands of `(push)` / `(assert)` / `(check-sat)` /
/// `(pop)` queries reusing the same AXIG, Tseitin variables, learned CDCL conflict clauses,
/// and learned theory congruence axioms.
pub struct Smt2Session {
    ctx: Smt2Ctx,
    frames: Vec<SessionFrame>,
    base_unsat: bool,
    unsupported_reason: Option<String>,
}

impl Smt2Session {
    pub fn new() -> Self {
        Self {
            ctx: Smt2Ctx::new(),
            frames: Vec::new(),
            base_unsat: false,
            unsupported_reason: None,
        }
    }

    pub fn aig_nodes(&self) -> usize {
        self.ctx.solver.circuit.num_nodes()
    }

    pub fn depth(&self) -> usize {
        self.frames.len()
    }

    pub fn push(&mut self, levels: usize) {
        for _ in 0..levels {
            let act_lit = Lit::pos(self.ctx.solver.sat.new_var());
            self.frames.push(SessionFrame {
                act_lit,
                saved_globals: Vec::new(),
                saved_declared_len: self.ctx.declared.len(),
                saved_macros: Vec::new(),
                saved_ufs: Vec::new(),
                saved_ack_sites_len: self.ctx.ack_sites.len(),
                saved_unsupported: self.unsupported_reason.clone(),
                trivially_unsat: false,
            });
        }
    }

    pub fn pop(&mut self, levels: usize) -> Result<(), String> {
        if levels > self.frames.len() {
            return Err(format!(
                "cannot pop {levels} frame(s): current stack depth is {}",
                self.frames.len()
            ));
        }
        for _ in 0..levels {
            let frame = self.frames.pop().unwrap();
            // Permanently disable all guarded clauses belonging to this popped frame.
            self.ctx.solver.sat.add_unit(frame.act_lit.neg());
            self.ctx.declared.truncate(frame.saved_declared_len);
            if self.ctx.ack_sites.len() != frame.saved_ack_sites_len {
                self.ctx.ack_sites.truncate(frame.saved_ack_sites_len);
                self.ctx.rebuild_ack_memo();
            }
            self.unsupported_reason = frame.saved_unsupported;
            for (k, prev) in frame.saved_globals.into_iter().rev() {
                match prev {
                    Some(v) => {
                        self.ctx.globals.insert(k, v);
                    }
                    None => {
                        self.ctx.globals.remove(&k);
                    }
                }
            }
            for (k, prev) in frame.saved_macros.into_iter().rev() {
                match prev {
                    Some(m) => {
                        self.ctx.macros.insert(k, m);
                    }
                    None => {
                        self.ctx.macros.remove(&k);
                    }
                }
            }
            for (k, prev) in frame.saved_ufs.into_iter().rev() {
                match prev {
                    Some(u) => {
                        self.ctx.ufs.insert(k, u);
                    }
                    None => {
                        self.ctx.ufs.remove(&k);
                    }
                }
            }
        }
        Ok(())
    }

    fn assert_signal(&mut self, sig: Signal) {
        if sig == Signal::TRUE {
            return;
        }
        if let Some(frame) = self.frames.last_mut() {
            if sig == Signal::FALSE {
                frame.trivially_unsat = true;
            } else {
                let lit = self.ctx.solver.lowerer.lower(
                    &self.ctx.solver.circuit,
                    &mut self.ctx.solver.sat,
                    sig,
                );
                self.ctx.solver.sat.add_clause(&[frame.act_lit.neg(), lit]);
            }
        } else if sig == Signal::FALSE {
            self.base_unsat = true;
        } else {
            let lit = self.ctx.solver.lowerer.lower(
                &self.ctx.solver.circuit,
                &mut self.ctx.solver.sat,
                sig,
            );
            if !self.ctx.solver.sat.add_unit(lit) {
                self.base_unsat = true;
            }
        }
    }

    pub fn check_sat(&mut self, timeout_ms: u64, produce_model: bool) -> SessionCheckResult {
        let t0 = Instant::now();
        if let Some(ref reason) = self.unsupported_reason {
            return SessionCheckResult {
                status: SolveStatus::Unknown,
                elapsed_us: t0.elapsed().as_micros(),
                model: BTreeMap::new(),
                reason: Some(reason.clone()),
            };
        }
        if self.base_unsat || self.frames.iter().any(|f| f.trivially_unsat) {
            return SessionCheckResult {
                status: SolveStatus::Unsat,
                elapsed_us: t0.elapsed().as_micros(),
                model: BTreeMap::new(),
                reason: None,
            };
        }
        let deadline = if timeout_ms > 0 {
            Some(t0 + Duration::from_millis(timeout_ms))
        } else {
            None
        };
        let assumps: Vec<Lit> = self.frames.iter().map(|f| f.act_lit).collect();
        let status = loop {
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    break SolveStatus::Unknown;
                }
            }
            let st = self
                .ctx
                .solver
                .sat
                .solve_with_assumptions_deadline(&assumps, None, deadline);
            if st != SolveStatus::Sat || !self.ctx.has_congruence_pairs() {
                break st;
            }
            let node_vals = self.ctx.eval_all_nodes_from_sat();
            let violated = self.ctx.encode_violated_congruence_axioms(&node_vals);
            if violated.is_empty() {
                break SolveStatus::Sat;
            }
            // Congruence axioms are valid theory tautologies for fixed base arrays/UFs,
            // so adding them as permanent level-0 unit clauses is 100% sound and carries
            // learned theory lemmas across all subsequent queries in the session!
            let mut contradiction = false;
            for ax in violated {
                if ax == Signal::FALSE {
                    contradiction = true;
                    break;
                }
                if ax != Signal::TRUE {
                    let lit = self.ctx.solver.lowerer.lower(
                        &self.ctx.solver.circuit,
                        &mut self.ctx.solver.sat,
                        ax,
                    );
                    if !self.ctx.solver.sat.add_unit(lit) {
                        self.base_unsat = true;
                        contradiction = true;
                        break;
                    }
                }
            }
            if contradiction {
                break SolveStatus::Unsat;
            }
        };
        let model = if produce_model && status == SolveStatus::Sat {
            self.ctx.extract_model_from_sat()
        } else {
            BTreeMap::new()
        };
        SessionCheckResult {
            status,
            elapsed_us: t0.elapsed().as_micros(),
            model,
            reason: if status == SolveStatus::Unknown {
                Some("timeout".to_string())
            } else {
                None
            },
        }
    }

    /// Execute an SMT-LIB2 snippet against this live session, returning one result per `(check-sat)`.
    pub fn exec_smt2(
        &mut self,
        smt2: &str,
        timeout_ms: u64,
        produce_model: bool,
    ) -> Result<Vec<SessionCheckResult>, String> {
        let commands = parse_commands(smt2)?;
        self.exec_commands(&commands, timeout_ms, produce_model)
    }

    fn exec_commands(
        &mut self,
        commands: &[Sexp<'_>],
        timeout_ms: u64,
        produce_model: bool,
    ) -> Result<Vec<SessionCheckResult>, String> {
        let mut results = Vec::new();
        for cmd in commands {
            let Some(items) = cmd.as_list() else {
                continue;
            };
            let Some(head) = items.first().and_then(Sexp::sym) else {
                continue;
            };
            match head {
                "set-logic" | "set-option" | "set-info" | "get-model" | "get-value" | "exit" => {}
                "push" => {
                    let n = match items.get(1).and_then(Sexp::sym) {
                        Some(s) => s
                            .parse::<usize>()
                            .map_err(|_| format!("invalid push count '{s}'"))?,
                        None => 1,
                    };
                    self.push(n);
                }
                "pop" => {
                    let n = match items.get(1).and_then(Sexp::sym) {
                        Some(s) => s
                            .parse::<usize>()
                            .map_err(|_| format!("invalid pop count '{s}'"))?,
                        None => 1,
                    };
                    self.pop(n)?;
                }
                "declare-const" => {
                    if items.len() != 3 {
                        return Err("declare-const expects 2 args".to_string());
                    }
                    let name = items[1]
                        .sym()
                        .ok_or_else(|| "declare-const name must be symbol".to_string())?;
                    match self.ctx.parse_sort(&items[2]) {
                        Ok(sort) => {
                            let prev = self.ctx.declare_var(name, sort);
                            if let Some(f) = self.frames.last_mut() {
                                f.saved_globals.push((name.to_string(), prev));
                            }
                        }
                        Err(LowerError::Unsupported(u)) => {
                            self.unsupported_reason = Some(u.0);
                        }
                        Err(LowerError::Parse(e)) => return Err(e),
                    }
                }
                "declare-fun" => {
                    if items.len() != 4 {
                        return Err("declare-fun expects 3 args".to_string());
                    }
                    let name = items[1]
                        .sym()
                        .ok_or_else(|| "declare-fun name must be symbol".to_string())?;
                    let arg_sorts = items[2]
                        .as_list()
                        .ok_or_else(|| "declare-fun arg sorts must be list".to_string())?;
                    if arg_sorts.is_empty() {
                        match self.ctx.parse_sort(&items[3]) {
                            Ok(sort) => {
                                let prev = self.ctx.declare_var(name, sort);
                                if let Some(f) = self.frames.last_mut() {
                                    f.saved_globals.push((name.to_string(), prev));
                                }
                            }
                            Err(LowerError::Unsupported(u)) => {
                                self.unsupported_reason = Some(u.0);
                            }
                            Err(LowerError::Parse(e)) => return Err(e),
                        }
                    } else {
                        match self.ctx.declare_uf(name, arg_sorts, &items[3]) {
                            Ok(prev) => {
                                if let Some(f) = self.frames.last_mut() {
                                    f.saved_ufs.push((name.to_string(), prev));
                                }
                            }
                            Err(LowerError::Unsupported(u)) => {
                                self.unsupported_reason = Some(u.0);
                            }
                            Err(LowerError::Parse(e)) => return Err(e),
                        }
                    }
                }
                "define-fun" => {
                    if items.len() != 5 {
                        return Err("define-fun expects 4 args".to_string());
                    }
                    let name = items[1]
                        .sym()
                        .ok_or_else(|| "define-fun name must be symbol".to_string())?;
                    let params_list = items[2]
                        .as_list()
                        .ok_or_else(|| "define-fun params must be list".to_string())?;
                    match self.ctx.parse_sort(&items[3]) {
                        Ok(_) => {}
                        Err(LowerError::Unsupported(u)) => {
                            self.unsupported_reason = Some(u.0);
                            continue;
                        }
                        Err(LowerError::Parse(e)) => return Err(e),
                    }
                    if params_list.is_empty() {
                        if self.unsupported_reason.is_some() {
                            continue;
                        }
                        match self.ctx.lower_term(&items[4]) {
                            Ok(val) => {
                                let prev = self.ctx.globals.insert(name.to_string(), val);
                                if let Some(f) = self.frames.last_mut() {
                                    f.saved_globals.push((name.to_string(), prev));
                                }
                            }
                            Err(LowerError::Unsupported(u)) => {
                                self.unsupported_reason = Some(u.0);
                            }
                            Err(LowerError::Parse(e)) => return Err(e),
                        }
                    } else {
                        let mut pnames = Vec::with_capacity(params_list.len());
                        for p in params_list {
                            let pair = p
                                .as_list()
                                .ok_or_else(|| "define-fun param must be (name sort)".to_string())?;
                            if pair.len() != 2 {
                                return Err("define-fun param must have 2 elements".to_string());
                            }
                            pnames.push(
                                pair[0]
                                    .sym()
                                    .ok_or_else(|| {
                                        "define-fun param name must be symbol".to_string()
                                    })?
                                    .to_string(),
                            );
                        }
                        let prev = self.ctx.macros.insert(
                            name.to_string(),
                            MacroDef {
                                params: pnames,
                                body: OwnedSexp::from_sexp(&items[4]),
                            },
                        );
                        if let Some(f) = self.frames.last_mut() {
                            f.saved_macros.push((name.to_string(), prev));
                        }
                    }
                }
                "assert" => {
                    if items.len() != 2 {
                        return Err("assert expects 1 arg".to_string());
                    }
                    if self.unsupported_reason.is_some() {
                        continue;
                    }
                    match self.ctx.lower_term(&items[1]) {
                        Ok(val) => {
                            let sig = val.as_bool()?;
                            self.assert_signal(sig);
                        }
                        Err(LowerError::Unsupported(u)) => {
                            self.unsupported_reason = Some(u.0);
                        }
                        Err(LowerError::Parse(e)) => return Err(e),
                    }
                }
                "check-sat" => {
                    results.push(self.check_sat(timeout_ms, produce_model));
                }
                other => {
                    self.unsupported_reason = Some(format!("unsupported SMT-LIB2 command '{other}'"));
                }
            }
        }
        Ok(results)
    }

    /// Fast batch path for high-query-count loops (e.g. `walker compact` / `pare_opt_hints`
    /// testing 20–2,048 candidate assumptions on one shared `QF_AUFBV` base contract):
    /// pushes a temporary frame, asserts each query expression, solves incrementally reusing
    /// learned CDCL clauses + congruence lemmas, and pops cleanly.
    pub fn check_batch(
        &mut self,
        queries: &[String],
        timeout_ms: u64,
        produce_model: bool,
    ) -> Result<Vec<SessionCheckResult>, String> {
        let mut out = Vec::with_capacity(queries.len());
        for q in queries {
            self.push(1);
            let parsed = parse_commands(q)?;
            let mut ran_check = false;
            for node in &parsed {
                let is_cmd = node
                    .as_list()
                    .and_then(|l| l.first())
                    .and_then(Sexp::sym)
                    .is_some_and(|h| {
                        matches!(
                            h,
                            "assert" | "define-fun" | "declare-const" | "declare-fun" | "check-sat"
                        )
                    });
                if is_cmd {
                    let res = self.exec_commands(std::slice::from_ref(node), timeout_ms, produce_model)?;
                    if let Some(last) = res.into_iter().last() {
                        out.push(last);
                        ran_check = true;
                    }
                } else if self.unsupported_reason.is_none() {
                    match self.ctx.lower_term(node) {
                        Ok(val) => {
                            let sig = val.as_bool()?;
                            self.assert_signal(sig);
                        }
                        Err(LowerError::Unsupported(u)) => {
                            self.unsupported_reason = Some(u.0);
                        }
                        Err(LowerError::Parse(e)) => {
                            let _ = self.pop(1);
                            return Err(e);
                        }
                    }
                }
            }
            if !ran_check {
                out.push(self.check_sat(timeout_ms, produce_model));
            }
            self.pop(1)?;
        }
        Ok(out)
    }

    fn eval_bv_u64_from_sat(&self, bv: &Bv) -> u64 {
        // A defined target may have bits outside the lowered SAT cone.
        // Re-evaluate from the complete input assignment before jumping.
        let nodes = self.ctx.eval_all_nodes_from_sat();
        bv.bits.iter().take(64).enumerate().fold(0, |acc, (i, sig)| {
            acc | (((nodes[sig.node()] ^ sig.is_inv()) as u64) << i)
        })
    }
}

impl Default for Smt2Session {
    fn default() -> Self {
        Self::new()
    }
}

pub(crate) mod proof_synth;
mod abduction;
pub use abduction::*;

mod discovery_cert;
pub use discovery_cert::*;

/// Variable declaration for `cegis_synth` (`width == 0` denotes `Bool`, `width >= 1` denotes `(_ BitVec width)`).
#[derive(Debug, Clone)]
pub struct SynthVar {
    pub name: String,
    pub width: usize,
}

/// Request for native in-process Counterexample-Guided Inductive Synthesis (`cegis_synth`).
#[derive(Debug, Clone)]
pub struct CegisSynthRequest {
    pub params: Vec<SynthVar>,
    pub inputs: Vec<SynthVar>,
    pub helpers_smt2: String,
    pub param_constraints_smt2: String,
    pub precond_smt2: String,
    pub spec_smt2: String,
    pub sketch_smt2: String,
    pub seed_inputs: Vec<BTreeMap<String, String>>,
    pub max_rounds: usize,
    pub timeout_ms: u64,
    pub max_threads: usize,
}

/// Result of `cegis_synth`:
/// - `SolveStatus::Sat`: `params` are **formally verified** across all `inputs` satisfying `precond_smt2`.
/// - `SolveStatus::Unsat`: **formally proved infeasible** (no `params` satisfy the discovered finite counterexample set).
/// - `SolveStatus::Unknown`: timeout, round cap, or unsupported theory (fail-closed).
#[derive(Debug, Clone)]
pub struct CegisSynthResult {
    pub status: SolveStatus,
    pub params: BTreeMap<String, ModelVal>,
    pub rounds: usize,
    pub cex_count: usize,
    pub elapsed_us: u128,
    pub reason: Option<String>,
}

fn parse_const_term_val(raw: &str, width: usize) -> Result<TermVal, String> {
    let s = raw.trim();
    if width == 0 {
        return match s {
            "true" | "1" | "#b1" => Ok(TermVal::Bool(Signal::TRUE)),
            "false" | "0" | "#b0" => Ok(TermVal::Bool(Signal::FALSE)),
            _ => Err(format!("invalid Bool seed value '{s}'")),
        };
    }
    let bv = if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")).or_else(|| s.strip_prefix("#x")) {
        let mut parsed = Bv::from_hex_str(hex)?;
        if parsed.width() < width {
            parsed = parsed.zero_ext(width - parsed.width());
        } else if parsed.width() > width {
            parsed = parsed.extract(width - 1, 0);
        }
        parsed
    } else if let Some(bin) = s.strip_prefix("#b").or_else(|| s.strip_prefix("0b")) {
        let mut parsed = Bv::from_bin_str(bin)?;
        if parsed.width() < width {
            parsed = parsed.zero_ext(width - parsed.width());
        } else if parsed.width() > width {
            parsed = parsed.extract(width - 1, 0);
        }
        parsed
    } else {
        Bv::from_decimal_str(s, width)?
    };
    Ok(TermVal::Bv(bv))
}

fn model_val_to_const_term(mv: &ModelVal, width: usize) -> Result<TermVal, String> {
    match (mv, width) {
        (ModelVal::Bool(b), 0) => Ok(TermVal::Bool(Signal::from_bool(*b))),
        (ModelVal::BvHex(hex), w) if w >= 1 => parse_const_term_val(hex, w),
        _ => Err(format!("model value {mv:?} does not match width {width}")),
    }
}

fn make_edge_const_term(width: usize, pattern_idx: usize, var_idx: usize) -> TermVal {
    if width == 0 {
        return TermVal::Bool(Signal::from_bool(((pattern_idx + var_idx) & 1) != 0));
    }
    let edge_bytes: [u8; 6] = [0x00, 0xFF, 0x01, 0x80, 0x55, 0xAA];
    let byte = edge_bytes[(pattern_idx + var_idx) % edge_bytes.len()];
    let mut bits = Vec::with_capacity(width);
    for i in 0..width {
        let b = if byte == 0x01 {
            i == 0
        } else if byte == 0x80 {
            i == width - 1
        } else {
            ((byte >> (i & 7)) & 1) != 0
        };
        bits.push(Signal::from_bool(b));
    }
    TermVal::Bv(Bv { bits })
}

fn const_term_to_canonical_key(tv: &TermVal) -> String {
    match tv {
        TermVal::Bool(s) => {
            if *s == Signal::TRUE {
                "true".to_string()
            } else {
                "false".to_string()
            }
        }
        TermVal::Bv(bv) => {
            let bits: Vec<bool> = bv.bits.iter().map(|&s| s == Signal::TRUE).collect();
            bits_to_hex_string(&bits)
        }
        TermVal::Array(_) => "array".to_string(),
    }
}

fn split_optional_defs_and_expr<'a>(
    cmds: &'a [Sexp<'a>],
    label: &str,
) -> Result<(Vec<&'a Sexp<'a>>, &'a Sexp<'a>), String> {
    if cmds.is_empty() {
        return Err(format!("{label} is empty"));
    }
    let mut defs = Vec::new();
    for c in &cmds[..cmds.len() - 1] {
        let is_def = c
            .as_list()
            .and_then(|l| l.first())
            .and_then(Sexp::sym)
            .is_some_and(|h| matches!(h, "define-fun" | "set-logic" | "set-option" | "set-info"));
        if !is_def {
            return Err(format!(
                "{label} may only contain leading define-fun helpers before the target expression"
            ));
        }
        defs.push(c);
    }
    Ok((defs, &cmds[cmds.len() - 1]))
}

fn exec_helper_defs_in_ctx(ctx: &mut Smt2Ctx, cmds: &[&Sexp<'_>]) -> Result<Option<String>, String> {
    for cmd in cmds {
        let Some(items) = cmd.as_list() else {
            continue;
        };
        let Some(head) = items.first().and_then(Sexp::sym) else {
            continue;
        };
        if head != "define-fun" {
            continue;
        }
        if items.len() != 5 {
            return Err("define-fun expects 4 args".to_string());
        }
        let name = items[1]
            .sym()
            .ok_or_else(|| "define-fun name must be symbol".to_string())?;
        let params_list = items[2]
            .as_list()
            .ok_or_else(|| "define-fun params must be list".to_string())?;
        match ctx.parse_sort(&items[3]) {
            Ok(_) => {}
            Err(LowerError::Unsupported(u)) => return Ok(Some(u.0)),
            Err(LowerError::Parse(e)) => return Err(e),
        }
        if params_list.is_empty() {
            match ctx.lower_term(&items[4]) {
                Ok(val) => {
                    ctx.globals.insert(name.to_string(), val);
                }
                Err(LowerError::Unsupported(u)) => return Ok(Some(u.0)),
                Err(LowerError::Parse(e)) => return Err(e),
            }
        } else {
            let mut pnames = Vec::with_capacity(params_list.len());
            for p in params_list {
                let pair = p
                    .as_list()
                    .ok_or_else(|| "define-fun param must be (name sort)".to_string())?;
                if pair.len() != 2 {
                    return Err("define-fun param must have 2 elements".to_string());
                }
                pnames.push(
                    pair[0]
                        .sym()
                        .ok_or_else(|| "define-fun param name must be symbol".to_string())?
                        .to_string(),
                );
            }
            ctx.macros.insert(
                name.to_string(),
                MacroDef {
                    params: pnames,
                    body: OwnedSexp::from_sexp(&items[4]),
                },
            );
        }
    }
    Ok(None)
}

fn lower_constraint_list_in_ctx(
    ctx: &mut Smt2Ctx,
    cmds: &[Sexp<'_>],
) -> Result<Result<Vec<Signal>, String>, String> {
    let mut sigs = Vec::new();
    for node in cmds {
        let expr = if let Some(items) = node.as_list() {
            if items.first().and_then(Sexp::sym) == Some("assert") && items.len() == 2 {
                &items[1]
            } else {
                node
            }
        } else {
            node
        };
        match ctx.lower_term(expr) {
            Ok(val) => sigs.push(val.as_bool()?),
            Err(LowerError::Unsupported(u)) => return Ok(Err(u.0)),
            Err(LowerError::Parse(e)) => return Err(e),
        }
    }
    Ok(Ok(sigs))
}

/// Native in-process Counterexample-Guided Inductive Synthesis (`cegis_synth`):
///
/// Finds concrete `params` such that for ALL `inputs`:
/// - Equivalence mode (`sketch_smt2` non-empty): `precond(inputs) => sketch(params, inputs) == spec(inputs)`
/// - Predicate mode (`sketch_smt2` empty):       `precond(inputs) => spec(params, inputs)`
///
/// Runs a persistent incremental CDCL synthesizer session (`synth_sess`, reusing learned clauses
/// across all rounds while partially evaluating concrete counterexamples into pure param circuits)
/// paired with a constant-specialized verifier (leveraging GF(2) XOR-cones, exact RingPoly CSE,
/// 256-bit exhaustive evaluation for `<= 24`-bit input domains, and parallel COI FRAIG!).
pub fn cegis_synth(req: &CegisSynthRequest) -> Result<CegisSynthResult, String> {
    cegis_synth_inner(req, None, None)
}

/// Native in-process CEGIS with direct single-pass `EVIS-CERT-v1` LRAT certification:
/// uses `< 50 us` 256-pattern concrete simulation to reject bad candidates, then runs the
/// winning universal verification obligation **once** directly through `solve_evbd_certified`
/// (zero re-parsing and zero duplicate verification solve).
pub fn cegis_synth_certified(
    req: &CegisSynthRequest,
    cert_max_bytes: usize,
) -> Result<(CegisSynthResult, Option<ObligationCert>, u128), String> {
    let mut cert_out: Option<(ObligationCert, u128)> = None;
    let res = cegis_synth_inner(req, Some((cert_max_bytes, &mut cert_out)), None)?;
    let (ob, us) = match cert_out {
        Some((o, u)) => (Some(o), u),
        None => (None, 0),
    };
    Ok((res, ob, us))
}

fn cegis_synth_inner(
    req: &CegisSynthRequest,
    mut cert_sink: Option<(usize, &mut Option<(ObligationCert, u128)>)>,
    mut objective: Option<&mut proof_synth::Objective>,
) -> Result<CegisSynthResult, String> {
    let t0 = Instant::now();
    let deadline = if req.timeout_ms > 0 {
        Some(t0 + Duration::from_millis(req.timeout_ms))
    } else {
        None
    };
    let rem_ms = |dl: Option<Instant>| -> u64 {
        match dl {
            Some(d) => d.saturating_duration_since(Instant::now()).as_millis().max(1) as u64,
            None => 0,
        }
    };

    if req.params.is_empty() {
        return Err("cegis_synth requires at least one parameter in 'params'".to_string());
    }
    let max_rounds = if req.max_rounds == 0 { 64 } else { req.max_rounds };

    // Parse all SMT-LIB2 templates ONCE upfront (zero re-parsing across CEGIS rounds!).
    let helper_cmds = if req.helpers_smt2.trim().is_empty() {
        Vec::new()
    } else {
        parse_commands(&req.helpers_smt2)?
    };
    let helper_refs: Vec<&Sexp<'_>> = helper_cmds.iter().collect();
    let param_constr_cmds = if req.param_constraints_smt2.trim().is_empty() {
        Vec::new()
    } else {
        parse_commands(&req.param_constraints_smt2)?
    };
    let precond_cmds = if req.precond_smt2.trim().is_empty() {
        Vec::new()
    } else {
        parse_commands(&req.precond_smt2)?
    };
    let spec_cmds = parse_commands(&req.spec_smt2)?;
    let (spec_defs, spec_expr) = split_optional_defs_and_expr(&spec_cmds, "spec_smt2")?;
    let predicate_mode = req.sketch_smt2.trim().is_empty();
    let sketch_cmds = if predicate_mode {
        Vec::new()
    } else {
        parse_commands(&req.sketch_smt2)?
    };
    let (sketch_defs, sketch_expr_opt) = if predicate_mode {
        (Vec::new(), None)
    } else {
        let (d, e) = split_optional_defs_and_expr(&sketch_cmds, "sketch_smt2")?;
        (d, Some(e))
    };

    // The synthesizer and verifier bind symbols in different orders. Never
    // allow a parameter, input or definition to shadow one of the others.
    let mut names = HashSet::new();
    for v in req.params.iter().chain(&req.inputs) {
        if v.name.is_empty() || !names.insert(v.name.as_str()) {
            return Err(format!("empty or duplicate synthesis variable '{}'", v.name));
        }
    }
    for cmd in helper_refs.iter().chain(&spec_defs).chain(&sketch_defs) {
        let items = cmd.as_list().ok_or("expected a helper definition")?;
        match items.first().and_then(Sexp::sym) {
            Some("set-logic" | "set-option" | "set-info") => {}
            Some("define-fun") if items.len() == 5 => {
                let name = items[1].sym().ok_or("expected a helper name")?;
                if !names.insert(name) {
                    return Err(format!("duplicate synthesis symbol '{name}'"));
                }
            }
            _ => return Err("expected define-fun in synthesis helpers".into()),
        }
    }

    // --- 1. Initialize persistent incremental synthesizer session (`synth_sess`) ---
    let mut synth_sess = Smt2Session::new();
    if let Some(u) = exec_helper_defs_in_ctx(&mut synth_sess.ctx, &helper_refs)? {
        return Ok(CegisSynthResult {
            status: SolveStatus::Unknown,
            params: BTreeMap::new(),
            rounds: 0,
            cex_count: 0,
            elapsed_us: t0.elapsed().as_micros(),
            reason: Some(u),
        });
    }
    for p in &req.params {
        let sort = if p.width == 0 {
            DeclSort::Bool
        } else {
            DeclSort::BitVec(p.width)
        };
        synth_sess.ctx.declare_var(&p.name, sort);
    }
    if !param_constr_cmds.is_empty() {
        match lower_constraint_list_in_ctx(&mut synth_sess.ctx, &param_constr_cmds)? {
            Ok(sigs) => {
                for s in sigs {
                    synth_sess.assert_signal(s);
                }
            }
            Err(u) => {
                return Ok(CegisSynthResult {
                    status: SolveStatus::Unknown,
                    params: BTreeMap::new(),
                    rounds: 0,
                    cex_count: 0,
                    elapsed_us: t0.elapsed().as_micros(),
                    reason: Some(u),
                });
            }
        }
    }

    if let Some(obj) = &mut objective {
        obj.compile(&mut synth_sess.ctx)?;
    }

    // Helper: instantiate one concrete counterexample `cex_map` into `synth_sess` via lexical
    // constant binding (partially evaluates `spec(cex)` and `sketch(params, cex)`!).
    // Returns `Ok(Ok(true))` if constraint was added, `Ok(Ok(false))` if `precond(cex)` was false,
    // or `Ok(Err(reason))` on unsupported theory.
    let add_cex_constraint =
        |sess: &mut Smt2Session,
         cex_map: &HashMap<String, TermVal>|
         -> Result<Result<bool, String>, String> {
            sess.ctx.scopes.push(cex_map.clone());
            let mut pre_sig = Signal::TRUE;
            if !precond_cmds.is_empty() {
                match lower_constraint_list_in_ctx(&mut sess.ctx, &precond_cmds)? {
                    Ok(sigs) => {
                        for s in sigs {
                            pre_sig = sess.ctx.solver.circuit.and(pre_sig, s);
                        }
                    }
                    Err(u) => {
                        sess.ctx.scopes.pop();
                        return Ok(Err(u));
                    }
                }
            }
            if pre_sig == Signal::FALSE {
                sess.ctx.scopes.pop();
                return Ok(Ok(false));
            }

            // Evaluate any leading local `define-fun`s inside `spec_smt2` / `sketch_smt2` into the
            // lexical scope so they bind to this concrete `cex` without leaking across rounds!
            for def_cmd in spec_defs.iter().chain(sketch_defs.iter()) {
                let Some(items) = def_cmd.as_list() else {
                    continue;
                };
                if items.first().and_then(Sexp::sym) != Some("define-fun") || items.len() != 5 {
                    continue;
                }
                let Some(name) = items[1].sym() else {
                    continue;
                };
                if items[2].as_list().is_some_and(|l| l.is_empty()) {
                    match sess.ctx.lower_term(&items[4]) {
                        Ok(val) => {
                            if let Some(top) = sess.ctx.scopes.last_mut() {
                                top.insert(name.to_string(), val);
                            }
                        }
                        Err(LowerError::Unsupported(u)) => {
                            sess.ctx.scopes.pop();
                            return Ok(Err(u.0));
                        }
                        Err(LowerError::Parse(e)) => {
                            sess.ctx.scopes.pop();
                            return Err(e);
                        }
                    }
                } else if let Some(u) = exec_helper_defs_in_ctx(&mut sess.ctx, &[def_cmd])? {
                    sess.ctx.scopes.pop();
                    return Ok(Err(u));
                }
            }

            let spec_val = match sess.ctx.lower_term(spec_expr) {
                Ok(v) => v,
                Err(LowerError::Unsupported(u)) => {
                    sess.ctx.scopes.pop();
                    return Ok(Err(u.0));
                }
                Err(LowerError::Parse(e)) => {
                    sess.ctx.scopes.pop();
                    return Err(e);
                }
            };
            let sat_sig = if let Some(sk_expr) = sketch_expr_opt {
                let sk_val = match sess.ctx.lower_term(sk_expr) {
                    Ok(v) => v,
                    Err(LowerError::Unsupported(u)) => {
                        sess.ctx.scopes.pop();
                        return Ok(Err(u.0));
                    }
                    Err(LowerError::Parse(e)) => {
                        sess.ctx.scopes.pop();
                        return Err(e);
                    }
                };
                match sess.ctx.terms_eq(&sk_val, &spec_val) {
                    Ok(eq) => eq,
                    Err(LowerError::Unsupported(u)) => {
                        sess.ctx.scopes.pop();
                        return Ok(Err(u.0));
                    }
                    Err(LowerError::Parse(e)) => {
                        sess.ctx.scopes.pop();
                        return Err(e);
                    }
                }
            } else {
                spec_val.as_bool()?
            };
            sess.ctx.scopes.pop();

            // Assert `pre_sig => sat_sig`, i.e. `!pre_sig | sat_sig`.
            let imp = sess.ctx.solver.circuit.or(pre_sig.inv(), sat_sig);
            sess.assert_signal(imp);
            Ok(Ok(true))
        };

    let mut cex_count = 0usize;
    let mut seen_cex: HashSet<Vec<String>> = HashSet::new();

    // Bitwise truth-table synthesis (e.g. VPTERNLOG imm8) benefits from
    // all eight rows up front. The old per-variable edge pattern repeated
    // rows for one-bit operands. Leave explicit caller seeds untouched.
    let truth_table = req.seed_inputs.is_empty()
        && (1..=3).contains(&req.inputs.len())
        && req.inputs.iter().all(|v| v.width <= 1);
    // For byte-to-byte matrix sketches, zero determines the affine
    // offset and the eight basis vectors expose all columns. These are
    // only synthesis examples. The verifier still checks arbitrary inputs.
    let byte_basis = matches!(req.inputs.as_slice(), [SynthVar { width: 8, .. }])
        && req.params.iter().any(|v| v.width == 64);
    // --- 2. Seed Round 0 (caller seeds + x86-64 edge seeds) ---
    if req.inputs.is_empty() {
        let empty = HashMap::new();
        if let Err(u) = add_cex_constraint(&mut synth_sess, &empty)? {
            return Ok(CegisSynthResult {
                status: SolveStatus::Unknown,
                params: BTreeMap::new(),
                rounds: 0,
                cex_count: 0,
                elapsed_us: t0.elapsed().as_micros(),
                reason: Some(u),
            });
        }
    } else {
        // Caller-supplied seeds first
        for seed in &req.seed_inputs {
            let mut map = HashMap::with_capacity(req.inputs.len());
            let mut key = Vec::with_capacity(req.inputs.len());
            let mut complete = true;
            for inp in &req.inputs {
                if let Some(raw) = seed.get(&inp.name) {
                    let tv = parse_const_term_val(raw, inp.width)?;
                    key.push(const_term_to_canonical_key(&tv));
                    map.insert(inp.name.clone(), tv);
                } else {
                    complete = false;
                    break;
                }
            }
            if complete && seen_cex.insert(key) {
                match add_cex_constraint(&mut synth_sess, &map)? {
                    Ok(added) => {
                        if added {
                            cex_count += 1;
                        }
                    }
                    Err(u) => {
                        return Ok(CegisSynthResult {
                            status: SolveStatus::Unknown,
                            params: BTreeMap::new(),
                            rounds: 0,
                            cex_count,
                            elapsed_us: t0.elapsed().as_micros(),
                            reason: Some(u),
                        });
                    }
                }
            }
        }
        if req.seed_inputs.is_empty() {
            let patterns = if truth_table {
                1 << req.inputs.len()
            } else if byte_basis {
                9
            } else {
                4
            };
            for pat in 0..patterns {
                let mut map = HashMap::with_capacity(req.inputs.len());
                let mut key = Vec::with_capacity(req.inputs.len());
                for (vi, inp) in req.inputs.iter().enumerate() {
                    let tv = if truth_table {
                        make_edge_const_term(inp.width, (pat >> vi) & 1, 0)
                    } else if byte_basis {
                        TermVal::Bv(Bv {
                            bits: (1..=8).map(|i| Signal::from_bool(i == pat)).collect(),
                        })
                    } else {
                        make_edge_const_term(inp.width, pat, vi)
                    };
                    key.push(const_term_to_canonical_key(&tv));
                    map.insert(inp.name.clone(), tv);
                }
                if seen_cex.insert(key) {
                    match add_cex_constraint(&mut synth_sess, &map)? {
                        Ok(added) => {
                            if added {
                                cex_count += 1;
                            }
                        }
                        Err(u) => {
                            return Ok(CegisSynthResult {
                                status: SolveStatus::Unknown,
                                params: BTreeMap::new(),
                                rounds: 0,
                                cex_count,
                                elapsed_us: t0.elapsed().as_micros(),
                                reason: Some(u),
                            });
                        }
                    }
                }
            }
        }
    }

    // --- 3. Main In-Process CEGIS Loop ---
    for round in 1..=max_rounds {
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                return Ok(CegisSynthResult {
                    status: SolveStatus::Unknown,
                    params: BTreeMap::new(),
                    rounds: round - 1,
                    cex_count,
                    elapsed_us: t0.elapsed().as_micros(),
                    reason: Some("timeout".to_string()),
                });
            }
        }

        // 3a. Synthesize candidate `params` from persistent incremental CDCL session
        let sres = synth_sess.check_sat(rem_ms(deadline), true);
        match sres.status {
            SolveStatus::Unsat => {
                if cert_sink.is_some() && let Some(obj) = &mut objective {
                    obj.record_examples(seen_cex, req.inputs.is_empty());
                }
                return Ok(CegisSynthResult {
                    status: SolveStatus::Unsat,
                    params: BTreeMap::new(),
                    rounds: round,
                    cex_count,
                    elapsed_us: t0.elapsed().as_micros(),
                    reason: None,
                });
            }
            SolveStatus::Unknown => {
                return Ok(CegisSynthResult {
                    status: SolveStatus::Unknown,
                    params: BTreeMap::new(),
                    rounds: round,
                    cex_count,
                    elapsed_us: t0.elapsed().as_micros(),
                    reason: sres.reason.or_else(|| Some("timeout".to_string())),
                });
            }
            SolveStatus::Sat => {}
        }

        // Extract candidate parameter assignment
        let mut cand_params: BTreeMap<String, ModelVal> = BTreeMap::new();
        for p in &req.params {
            let mv = sres.model.get(&p.name).cloned().unwrap_or_else(|| {
                if p.width == 0 {
                    ModelVal::Bool(false)
                } else {
                    ModelVal::BvHex(bits_to_hex_string(&vec![false; p.width]))
                }
            });
            cand_params.insert(p.name.clone(), mv);
        }

        // No inputs remain to verify. Use the same fail-closed certification
        // path as other already-proved discovery obligations.
        if req.inputs.is_empty() {
            if let Some((cert_max_bytes, ref mut slot)) = cert_sink {
                let t_cert = Instant::now();
                let ob = match discovery_cert::build_cegis_evbd_parsed(
                    req,
                    &cand_params,
                    &helper_cmds,
                    &param_constr_cmds,
                    &precond_cmds,
                    &spec_defs,
                    spec_expr,
                    &sketch_defs,
                    sketch_expr_opt,
                )? {
                    Ok(slab) => discovery_cert::certify_evbd_slab(
                        slab,
                        rem_ms(deadline),
                        req.max_threads,
                        cert_max_bytes,
                    )?,
                    Err(r) => ObligationCert::unsupported(r),
                };
                **slot = Some((ob, t_cert.elapsed().as_micros()));
            }
            if let Some(obj) = &mut objective
                && obj.tighten(&mut synth_sess, &cand_params)
            {
                continue;
            }
            return Ok(CegisSynthResult {
                status: SolveStatus::Sat,
                params: cand_params,
                rounds: round,
                cex_count,
                elapsed_us: t0.elapsed().as_micros(),
                reason: None,
            });
        }

        // 3b. Constant-specialized verification across ALL `inputs`:
        //     ∃ inputs. precond(inputs) ∧ (sketch(cand_params, inputs) != spec(inputs))
        let mut vctx = Smt2Ctx::new();
        vctx.enable_ring = true;
        if let Some(u) = exec_helper_defs_in_ctx(&mut vctx, &helper_refs)? {
            return Ok(CegisSynthResult {
                status: SolveStatus::Unknown,
                params: BTreeMap::new(),
                rounds: round,
                cex_count,
                elapsed_us: t0.elapsed().as_micros(),
                reason: Some(u),
            });
        }
        // Bind `cand_params` as exact constants so `sketch` constant-folds completely!
        for p in &req.params {
            let cval = model_val_to_const_term(&cand_params[&p.name], p.width)?;
            vctx.globals.insert(p.name.clone(), cval);
        }
        // Declare universally quantified `inputs` as free variables!
        for inp in &req.inputs {
            let sort = if inp.width == 0 {
                DeclSort::Bool
            } else {
                DeclSort::BitVec(inp.width)
            };
            vctx.declare_var(&inp.name, sort);
        }
        if !precond_cmds.is_empty() {
            match lower_constraint_list_in_ctx(&mut vctx, &precond_cmds)? {
                Ok(sigs) => vctx.assertions.extend(sigs),
                Err(u) => {
                    return Ok(CegisSynthResult {
                        status: SolveStatus::Unknown,
                        params: BTreeMap::new(),
                        rounds: round,
                        cex_count,
                        elapsed_us: t0.elapsed().as_micros(),
                        reason: Some(u),
                    });
                }
            }
        }
        if let Some(u) = exec_helper_defs_in_ctx(&mut vctx, &spec_defs)? {
            return Ok(CegisSynthResult {
                status: SolveStatus::Unknown,
                params: BTreeMap::new(),
                rounds: round,
                cex_count,
                elapsed_us: t0.elapsed().as_micros(),
                reason: Some(u),
            });
        }
        if let Some(u) = exec_helper_defs_in_ctx(&mut vctx, &sketch_defs)? {
            return Ok(CegisSynthResult {
                status: SolveStatus::Unknown,
                params: BTreeMap::new(),
                rounds: round,
                cex_count,
                elapsed_us: t0.elapsed().as_micros(),
                reason: Some(u),
            });
        }
        let v_spec = match vctx.lower_term(spec_expr) {
            Ok(v) => v,
            Err(LowerError::Unsupported(u)) => {
                return Ok(CegisSynthResult {
                    status: SolveStatus::Unknown,
                    params: BTreeMap::new(),
                    rounds: round,
                    cex_count,
                    elapsed_us: t0.elapsed().as_micros(),
                    reason: Some(u.0),
                });
            }
            Err(LowerError::Parse(e)) => return Err(e),
        };
        let v_bad = if let Some(sk_expr) = sketch_expr_opt {
            let v_sk = match vctx.lower_term(sk_expr) {
                Ok(v) => v,
                Err(LowerError::Unsupported(u)) => {
                    return Ok(CegisSynthResult {
                        status: SolveStatus::Unknown,
                        params: BTreeMap::new(),
                        rounds: round,
                        cex_count,
                        elapsed_us: t0.elapsed().as_micros(),
                        reason: Some(u.0),
                    });
                }
                Err(LowerError::Parse(e)) => return Err(e),
            };
            match vctx.terms_eq(&v_sk, &v_spec) {
                Ok(eq) => eq.inv(),
                Err(LowerError::Unsupported(u)) => {
                    return Ok(CegisSynthResult {
                        status: SolveStatus::Unknown,
                        params: BTreeMap::new(),
                        rounds: round,
                        cex_count,
                        elapsed_us: t0.elapsed().as_micros(),
                        reason: Some(u.0),
                    });
                }
                Err(LowerError::Parse(e)) => return Err(e),
            }
        } else {
            v_spec.as_bool()?.inv()
        };
        vctx.assertions.push(v_bad);

        let mut direct_cert: Option<(ObligationCert, u128)> = None;
        let (v_status, v_model) = if vctx.has_congruence_pairs() {
            let st = vctx.solve_with_lazy_ackermann(deadline);
            let m = if st == SolveStatus::Sat {
                vctx.extract_model_from_sat()
            } else {
                BTreeMap::new()
            };
            if st == SolveStatus::Unsat && cert_sink.is_some() {
                direct_cert = Some((
                    ObligationCert::unsupported(
                        "EVIS-CERT-v1 supports pure QF_BV only (UF/Array congruence pairs present)",
                    ),
                    0,
                ));
            }
            (st, m)
        } else if let Some((cert_max_bytes, _)) = cert_sink.as_ref() {
            // Direct single-pass certified verifier:
            // 1) `< 50 us` 256-pattern concrete sim rejects wrong candidates without touching EVBD/LRAT.
            if let Some(sim_model) =
                crate::aig::try_fast_sim_sat(&vctx.solver.circuit, &vctx.assertions)
            {
                (SolveStatus::Sat, vctx.extract_model(&sim_model))
            } else {
                // 2) Candidate passed 256-pattern filter -> verify & certify in ONE single pass!
                let t_cert = Instant::now();
                match discovery_cert::build_cegis_evbd_parsed(
                    req,
                    &cand_params,
                    &helper_cmds,
                    &param_constr_cmds,
                    &precond_cmds,
                    &spec_defs,
                    spec_expr,
                    &sketch_defs,
                    sketch_expr_opt,
                )? {
                    Ok(slab) => {
                        let sha = crate::lrat::bytes_to_hex(&crate::lrat::sha256_bytes(&slab));
                        let cres = crate::bv_cert::solve_evbd_certified(
                            &slab,
                            rem_ms(deadline),
                            true,
                            true,
                            false,
                            req.max_threads,
                            CutPlanOptions::default(),
                            *cert_max_bytes,
                        )?;
                        let cert_us = t_cert.elapsed().as_micros();
                        match cres.solve.status {
                            SolveStatus::Unsat => {
                                direct_cert = Some((
                                    ObligationCert {
                                        evbd_slab: slab,
                                        evbd_sha256_hex: sha,
                                        outcome: cres.cert,
                                    },
                                    cert_us,
                                ));
                                (SolveStatus::Unsat, BTreeMap::new())
                            }
                            SolveStatus::Sat => (SolveStatus::Sat, cres.solve.model),
                            SolveStatus::Unknown => {
                                // Certified solver timed out; run a brief AIG/RingPoly fallback so
                                // discovery still returns the verified candidate + `timeout` cert!
                                let fb_dl = Some(Instant::now() + Duration::from_millis(150));
                                let vres = coi_partition_and_solve_opts(
                                    &vctx.solver.circuit,
                                    &vctx.assertions,
                                    fb_dl,
                                    true,
                                    req.max_threads,
                                    true,
                                );
                                if vres.status == SolveStatus::Unsat {
                                    direct_cert = Some((ObligationCert::timeout(), cert_us));
                                }
                                let m = if vres.status == SolveStatus::Sat {
                                    vctx.extract_model(&vres.input_model)
                                } else {
                                    BTreeMap::new()
                                };
                                (vres.status, m)
                            }
                        }
                    }
                    Err(reason) => {
                        let cert_us = t_cert.elapsed().as_micros();
                        let vres = coi_partition_and_solve_opts(
                            &vctx.solver.circuit,
                            &vctx.assertions,
                            deadline,
                            true,
                            req.max_threads,
                            true,
                        );
                        if vres.status == SolveStatus::Unsat {
                            direct_cert = Some((ObligationCert::unsupported(reason), cert_us));
                        }
                        let m = if vres.status == SolveStatus::Sat {
                            vctx.extract_model(&vres.input_model)
                        } else {
                            BTreeMap::new()
                        };
                        (vres.status, m)
                    }
                }
            }
        } else {
            let vres = coi_partition_and_solve_opts(
                &vctx.solver.circuit,
                &vctx.assertions,
                deadline,
                true,
                req.max_threads,
                true,
            );
            let m = if vres.status == SolveStatus::Sat {
                vctx.extract_model(&vres.input_model)
            } else {
                BTreeMap::new()
            };
            (vres.status, m)
        };

        match v_status {
            SolveStatus::Unsat => {
                // Formally verified across ALL inputs!
                if let (Some((_, slot)), Some(dc)) = (cert_sink.as_mut(), direct_cert) {
                    **slot = Some(dc);
                }
                if let Some(obj) = &mut objective
                    && obj.tighten(&mut synth_sess, &cand_params)
                {
                    continue;
                }
                return Ok(CegisSynthResult {
                    status: SolveStatus::Sat,
                    params: cand_params,
                    rounds: round,
                    cex_count,
                    elapsed_us: t0.elapsed().as_micros(),
                    reason: None,
                });
            }
            SolveStatus::Unknown => {
                return Ok(CegisSynthResult {
                    status: SolveStatus::Unknown,
                    params: BTreeMap::new(),
                    rounds: round,
                    cex_count,
                    elapsed_us: t0.elapsed().as_micros(),
                    reason: Some("verification timeout".to_string()),
                });
            }
            SolveStatus::Sat => {
                // Extract concrete counterexample and add permanently to `synth_sess`!
                let mut cex_map = HashMap::with_capacity(req.inputs.len());
                let mut cex_key = Vec::with_capacity(req.inputs.len());
                for inp in &req.inputs {
                    let mv = v_model.get(&inp.name).cloned().unwrap_or_else(|| {
                        if inp.width == 0 {
                            ModelVal::Bool(false)
                        } else {
                            ModelVal::BvHex(bits_to_hex_string(&vec![false; inp.width]))
                        }
                    });
                    let tv = model_val_to_const_term(&mv, inp.width)?;
                    cex_key.push(const_term_to_canonical_key(&tv));
                    cex_map.insert(inp.name.clone(), tv);
                }
                if !seen_cex.insert(cex_key) {
                    return Ok(CegisSynthResult {
                        status: SolveStatus::Unknown,
                        params: BTreeMap::new(),
                        rounds: round,
                        cex_count,
                        elapsed_us: t0.elapsed().as_micros(),
                        reason: Some("duplicate counterexample in cegis_synth".to_string()),
                    });
                }
                match add_cex_constraint(&mut synth_sess, &cex_map)? {
                    Ok(added) => {
                        if added {
                            cex_count += 1;
                        }
                    }
                    Err(u) => {
                        return Ok(CegisSynthResult {
                            status: SolveStatus::Unknown,
                            params: BTreeMap::new(),
                            rounds: round,
                            cex_count,
                            elapsed_us: t0.elapsed().as_micros(),
                            reason: Some(u),
                        });
                    }
                }
            }
        }
    }

    Ok(CegisSynthResult {
        status: SolveStatus::Unknown,
        params: BTreeMap::new(),
        rounds: max_rounds,
        cex_count,
        elapsed_us: t0.elapsed().as_micros(),
        reason: Some(format!("max_rounds ({max_rounds}) reached")),
    })
}
