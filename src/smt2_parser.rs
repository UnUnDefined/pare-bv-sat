//! Fast, zero-dependency `QF_BV` SMT-LIB2 reader and FRAIG-accelerated solver.
//!
//! Designed specifically for flat SSA SMT-LIB2 emitted by `UnUnDefined/pare`'s
//! `tools/pare_x86_core/solver.py` (`Printer`) as well as general Z3-printed `QF_BV`
//! queries (including arbitrary-width `1..=4096+` bit-vectors, `|quoted|` symbols,
//! `(_ bvN W)` constants exceeding `u64`, `#x`/`#b` literals, `define-fun`, `let`,
//! and strict SMT-LIB2 shift/division semantics).

use std::collections::{BTreeMap, HashMap, HashSet};
use std::time::{Duration, Instant};

use crate::aig::{Gate, Signal, coi_partition_and_solve_mt, eval_sig_sim, simulate_circuit_256};
use crate::bv::{Bv, BvSolver, bits_to_hex_string};
use crate::sat::{Lit, SolveStatus};
use crate::smt2_ring::{BvMeta, RingPoly, RingTable, U256, UInterval};

#[derive(Debug, Clone)]
pub enum ModelVal {
    Bool(bool),
    BvHex(String),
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
    pub reason: Option<String>,
}

#[derive(Debug, Clone)]
enum TermVal {
    Bool(Signal),
    Bv(Bv),
}

impl TermVal {
    fn as_bool(&self) -> Result<Signal, String> {
        match self {
            TermVal::Bool(s) => Ok(*s),
            TermVal::Bv(b) => Err(format!("expected Bool, got BitVec({})", b.width())),
        }
    }

    fn as_bv(&self) -> Result<&Bv, String> {
        match self {
            TermVal::Bv(b) => Ok(b),
            TermVal::Bool(_) => Err("expected BitVec, got Bool".to_string()),
        }
    }
}

#[derive(Debug, Clone)]
enum DeclSort {
    Bool,
    BitVec(usize),
}

#[derive(Debug, Clone, Copy)]
enum UnsignedCmp {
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

struct UnsupportedTheory(String);

enum LowerError {
    Unsupported(UnsupportedTheory),
    Parse(String),
}

impl From<String> for LowerError {
    fn from(s: String) -> Self {
        LowerError::Parse(s)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum OwnedSexp {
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

struct Smt2Ctx {
    solver: BvSolver,
    /// Declared free variables (name -> TermVal) preserved for model extraction.
    declared: Vec<(String, TermVal)>,
    /// Global term environment (declared consts + 0-arg define-funs).
    globals: HashMap<String, TermVal>,
    /// Parameterized define-fun macros.
    macros: HashMap<String, MacroDef>,
    /// Lexical `let` / macro-parameter scopes.
    scopes: Vec<HashMap<String, TermVal>>,
    assertions: Vec<Signal>,
    /// Exact mod-2^w commutative-ring normalizer + carry-chain tracker (width <= 256).
    ring: RingTable,
    bv_meta: HashMap<Vec<Signal>, BvMeta>,
    /// Precondition-derived unsigned variable intervals (only used in one-shot `solve_smt2`).
    var_bounds: HashMap<String, UInterval>,
    /// Set true while lowering top-level var-vs-const precondition assertions so SAT models
    /// always keep those constraints enforced!
    bypass_interval_cmp: bool,
}

impl Smt2Ctx {
    fn new() -> Self {
        Self {
            solver: BvSolver::new(64),
            declared: Vec::new(),
            globals: HashMap::new(),
            macros: HashMap::new(),
            scopes: Vec::new(),
            assertions: Vec::new(),
            ring: RingTable::new(),
            bv_meta: HashMap::new(),
            var_bounds: HashMap::new(),
            bypass_interval_cmp: false,
        }
    }

    fn get_meta(&mut self, bv: &Bv) -> BvMeta {
        let w = bv.width();
        if w > 256 {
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
        let aid = self.ring.atom_for(bv);
        BvMeta {
            interval: Some(UInterval::full(w)),
            poly: Some(RingPoly::atom(w, aid)),
            slice_of: None,
            src_id: None,
        }
    }

    fn record_meta(&mut self, bv: &Bv, meta: BvMeta) {
        if bv.width() <= 256 && (meta.poly.is_some() || meta.interval.is_some() || meta.slice_of.is_some()) {
            self.bv_meta.insert(bv.bits.clone(), meta);
        }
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
            Sexp::List(items) if items.first().and_then(Sexp::sym) == Some("Array") => {
                Err(LowerError::Unsupported(UnsupportedTheory(
                    "Array sort (QF_ABV) not supported in QF_BV engine".to_string(),
                )))
            }
            other => Err(LowerError::Unsupported(UnsupportedTheory(format!(
                "unsupported sort: {other:?}"
            )))),
        }
    }

    fn declare_var(&mut self, name: &str, sort: DeclSort) -> Option<TermVal> {
        let val = match sort {
            DeclSort::Bool => TermVal::Bool(self.solver.circuit.new_input()),
            DeclSort::BitVec(w) => {
                let mut bits = Vec::with_capacity(w);
                for _ in 0..w {
                    bits.push(self.solver.circuit.new_input());
                }
                let bv = Bv { bits };
                if w <= 256 {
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
        };
        self.declared.push((name.to_string(), val.clone()));
        self.globals.insert(name.to_string(), val)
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

                self.lower_op(head, args)
            }
        }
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
                if params.len() != 2 || params[0] < params[1] || params[0] >= bv.width() {
                    return Err(LowerError::Parse(format!(
                        "invalid extract params {params:?} for width {}",
                        bv.width()
                    )));
                }
                let hi = params[0];
                let lo = params[1];
                let out_bv = bv.extract(hi, lo);
                if bv.width() <= 256 {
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
                    let interval = src_meta.interval.map(|iv| {
                        let shifted = UInterval::lshr_const(iv, lo);
                        if hi + 1 == bv.width() || shifted.hi <= U256::mask(out_w) {
                            shifted
                        } else {
                            UInterval::full(out_w)
                        }
                    });
                    let aid = self.ring.atom_for(&out_bv);
                    self.record_meta(
                        &out_bv,
                        BvMeta {
                            interval,
                            poly: Some(RingPoly::atom(out_w, aid)),
                            slice_of: Some((src_id, bv.width(), hi, lo)),
                            src_id: None,
                        },
                    );
                }
                Ok(TermVal::Bv(out_bv))
            }
            "zero_extend" => {
                if params.len() != 1 {
                    return Err(LowerError::Parse("zero_extend expects 1 param".to_string()));
                }
                let pad = params[0];
                let out_bv = bv.zero_ext(pad);
                if out_bv.width() <= 256 {
                    let src_meta = self.get_meta(bv);
                    let zmeta = self.ring.zext_meta(bv, &src_meta, pad);
                    self.record_meta(&out_bv, zmeta);
                }
                Ok(TermVal::Bv(out_bv))
            }
            "sign_extend" => {
                if params.len() != 1 {
                    return Err(LowerError::Parse("sign_extend expects 1 param".to_string()));
                }
                Ok(TermVal::Bv(bv.sign_ext(params[0])))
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
                match (t, e) {
                    (TermVal::Bool(tb), TermVal::Bool(eb)) => {
                        Ok(TermVal::Bool(self.solver.circuit.ite(c, tb, eb)))
                    }
                    (TermVal::Bv(tb), TermVal::Bv(eb)) => {
                        if tb.width() != eb.width() {
                            return Err(LowerError::Parse("ite branch width mismatch".to_string()));
                        }
                        if c == Signal::TRUE {
                            return Ok(TermVal::Bv(tb));
                        }
                        if c == Signal::FALSE {
                            return Ok(TermVal::Bv(eb));
                        }
                        let res = self.solver.bv_ite(c, &tb, &eb);
                        if res.width() <= 256 {
                            let mt = self.get_meta(&tb);
                            let me = self.get_meta(&eb);
                            let interval = match (mt.interval, me.interval) {
                                (Some(it), Some(ie)) => Some(UInterval::join(it, ie)),
                                _ => None,
                            };
                            let aid = self.ring.atom_for(&res);
                            self.record_meta(
                                &res,
                                BvMeta {
                                    interval,
                                    poly: Some(RingPoly::atom(res.width(), aid)),
                                    slice_of: None,
                                    src_id: None,
                                },
                            );
                        }
                        Ok(TermVal::Bv(res))
                    }
                    _ => Err(LowerError::Parse("ite branch sort mismatch".to_string())),
                }
            }

            // --- Unary BV operators ---
            "bvnot" => {
                if args.len() != 1 {
                    return Err(LowerError::Parse("bvnot expects 1 arg".to_string()));
                }
                let a = self.lower_term(&args[0])?;
                Ok(TermVal::Bv(a.as_bv()?.bit_not()))
            }
            "bvneg" => {
                if args.len() != 1 {
                    return Err(LowerError::Parse("bvneg expects 1 arg".to_string()));
                }
                let a = self.lower_term(&args[0])?;
                let ab = a.as_bv()?;
                let res = self.solver.bv_neg(ab);
                if res.width() <= 256 {
                    let ma = self.get_meta(ab);
                    let poly = ma.poly.map(|p| p.neg());
                    self.record_meta(
                        &res,
                        BvMeta {
                            interval: Some(UInterval::full(res.width())),
                            poly,
                            slice_of: None,
                            src_id: None,
                        },
                    );
                }
                Ok(TermVal::Bv(res))
            }

            // --- Associative / Binary BV operators with Ring + Interval tracking ---
            "bvadd" => self.fold_bv_meta(args, |s, a, b| s.bv_add_carry(a, b, Signal::FALSE).0, |ma, mb, w| {
                let (iv, no_ovf) = match (ma.interval, mb.interval) {
                    (Some(ia), Some(ib)) => UInterval::add(ia, ib, w),
                    _ => (UInterval::full(w), false),
                };
                let poly = match (ma.poly.as_ref(), mb.poly.as_ref()) {
                    (Some(pa), Some(pb)) => pa.add(pb, no_ovf),
                    _ => None,
                };
                BvMeta { interval: Some(iv), poly, slice_of: None, src_id: None }
            }),
            "bvsub" => self.fold_bv_meta(args, |s, a, b| s.bv_sub_borrow(a, b).0, |ma, mb, w| {
                let (iv, no_ovf) = match (ma.interval, mb.interval) {
                    (Some(ia), Some(ib)) => UInterval::sub(ia, ib, w),
                    _ => (UInterval::full(w), false),
                };
                let poly = match (ma.poly.as_ref(), mb.poly.as_ref()) {
                    (Some(pa), Some(pb)) => pa.sub(pb, no_ovf),
                    _ => None,
                };
                BvMeta { interval: Some(iv), poly, slice_of: None, src_id: None }
            }),
            "bvmul" => self.fold_bv_meta(args, |s, a, b| s.bv_mul(a, b), |ma, mb, w| {
                let (iv, no_ovf) = match (ma.interval, mb.interval) {
                    (Some(ia), Some(ib)) => UInterval::mul(ia, ib, w),
                    _ => (UInterval::full(w), false),
                };
                let poly = match (ma.poly.as_ref(), mb.poly.as_ref()) {
                    (Some(pa), Some(pb)) => pa.mul(pb, no_ovf),
                    _ => None,
                };
                BvMeta { interval: Some(iv), poly, slice_of: None, src_id: None }
            }),
            "bvand" => self.fold_bv_meta(args, |s, a, b| s.bv_and(a, b), |ma, mb, w| {
                let iv = match (ma.interval, mb.interval) {
                    (Some(ia), Some(ib)) => UInterval::bitand(ia, ib),
                    _ => UInterval::full(w),
                };
                BvMeta { interval: Some(iv), poly: None, slice_of: None, src_id: None }
            }),
            "bvor" => self.fold_bv_meta(args, |s, a, b| s.bv_or(a, b), |ma, mb, w| {
                let iv = match (ma.interval, mb.interval) {
                    (Some(ia), Some(ib)) => UInterval::bitor(ia, ib, w),
                    _ => UInterval::full(w),
                };
                BvMeta { interval: Some(iv), poly: None, slice_of: None, src_id: None }
            }),
            "bvxor" => self.fold_bv(args, |s, a, b| s.bv_xor(a, b)),
            "bvnand" => self.bin_bv(args, |s, a, b| s.bv_and(a, b).bit_not()),
            "bvnor" => self.bin_bv(args, |s, a, b| s.bv_or(a, b).bit_not()),
            "bvxnor" => self.bin_bv(args, |s, a, b| s.bv_xor(a, b).bit_not()),
            "bvudiv" => self.bin_bv(args, |s, a, b| s.bv_udiv_urem(a, b).0),
            "bvurem" => self.bin_bv(args, |s, a, b| s.bv_udiv_urem(a, b).1),
            "bvsdiv" => self.bin_bv(args, |s, a, b| s.bv_sdiv_srem(a, b).0),
            "bvsrem" => self.bin_bv(args, |s, a, b| s.bv_sdiv_srem(a, b).1),
            // Strict SMT-LIB2 shift semantics (`shift >= width => 0 / sign-fill`)!
            "bvshl" => {
                if args.len() != 2 {
                    return Err(LowerError::Parse("bvshl expects 2 args".to_string()));
                }
                let a = self.lower_term(&args[0])?;
                let b = self.lower_term(&args[1])?;
                let ab = a.as_bv()?;
                let bb = b.as_bv()?;
                if ab.width() != bb.width() {
                    return Err(LowerError::Parse("BV operand width mismatch".to_string()));
                }
                let res = self.solver.bv_shl_smt2(ab, bb);
                if res.width() <= 256 {
                    if let Some(sh) = bb.as_const() {
                        let sh_usize = sh.min(res.width() as u64) as usize;
                        let ma = self.get_meta(ab);
                        let (iv, no_ovf) = match ma.interval {
                            Some(ia) => UInterval::shl_const(ia, sh_usize, res.width()),
                            None => (UInterval::full(res.width()), false),
                        };
                        let poly = ma.poly.map(|p| p.shl_const(sh_usize, no_ovf));
                        self.record_meta(
                            &res,
                            BvMeta { interval: Some(iv), poly, slice_of: None, src_id: None },
                        );
                    }
                }
                Ok(TermVal::Bv(res))
            }
            "bvlshr" => {
                if args.len() != 2 {
                    return Err(LowerError::Parse("bvlshr expects 2 args".to_string()));
                }
                let a = self.lower_term(&args[0])?;
                let b = self.lower_term(&args[1])?;
                let ab = a.as_bv()?;
                let bb = b.as_bv()?;
                if ab.width() != bb.width() {
                    return Err(LowerError::Parse("BV operand width mismatch".to_string()));
                }
                let res = self.solver.bv_lshr_smt2(ab, bb);
                if res.width() <= 256 {
                    if let Some(sh) = bb.as_const() {
                        let sh_usize = sh.min(res.width() as u64) as usize;
                        let ma = self.get_meta(ab);
                        let iv = ma
                            .interval
                            .map(|ia| UInterval::lshr_const(ia, sh_usize))
                            .unwrap_or_else(|| UInterval::full(res.width()));
                        let aid = self.ring.atom_for(&res);
                        self.record_meta(
                            &res,
                            BvMeta {
                                interval: Some(iv),
                                poly: Some(RingPoly::atom(res.width(), aid)),
                                slice_of: None,
                                src_id: None,
                            },
                        );
                    }
                }
                Ok(TermVal::Bv(res))
            }
            "bvashr" => self.bin_bv(args, |s, a, b| s.bv_ashr_smt2(a, b)),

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
                    let rb = rhs.as_bv()?;
                    let next = Bv::concat(&acc, rb);
                    if next.width() <= 256 {
                        let ma = self.get_meta(&acc);
                        let mb = self.get_meta(rb);
                        let cm = self.ring.concat_meta(&acc, &ma, rb, &mb, &next);
                        self.record_meta(&next, cm);
                    }
                    acc = next;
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

            "select" | "store" => Err(LowerError::Unsupported(UnsupportedTheory(format!(
                "array operator '{op}' not supported in QF_BV engine"
            )))),
            other => Err(LowerError::Unsupported(UnsupportedTheory(format!(
                "unsupported SMT-LIB2 operator '{other}'"
            )))),
        }
    }

    fn terms_eq(&mut self, a: &TermVal, b: &TermVal) -> Result<Signal, LowerError> {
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
                if ba.width() <= 256 {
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
            _ => Err(LowerError::Parse("equality sort mismatch".to_string())),
        }
    }

    fn fold_bv_meta(
        &mut self,
        args: &[Sexp<'_>],
        f: fn(&mut BvSolver, &Bv, &Bv) -> Bv,
        m_fn: fn(&BvMeta, &BvMeta, usize) -> BvMeta,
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
            let w = acc.width();
            let next = f(&mut self.solver, &acc, rb);
            if w <= 256 {
                let ma = self.get_meta(&acc);
                let mb = self.get_meta(rb);
                let mut m = m_fn(&ma, &mb, w);
                if m.poly.is_none() {
                    let aid = self.ring.atom_for(&next);
                    m.poly = Some(RingPoly::atom(w, aid));
                }
                self.record_meta(&next, m);
            }
            acc = next;
        }
        Ok(TermVal::Bv(acc))
    }

    fn cmp_bv_unsigned(&mut self, args: &[Sexp<'_>], kind: UnsignedCmp) -> Result<TermVal, LowerError> {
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
        if !self.bypass_interval_cmp && ab.width() <= 256 {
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

    fn extract_model(&self, input_model: &[bool]) -> BTreeMap<String, ModelVal> {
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
            }
        }
        out
    }
}

/// Parse and solve a `QF_BV` SMT-LIB2 script with optional FRAIG SAT-sweeping and wall-clock timeout.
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
/// - Lazily accepts `(set-logic QF_AUFBV)` / `QF_ABV` / `QF_UFBV` / `ALL` headers and only
///   returns `Unknown` if an actual `Array` sort, non-nullary UF, or unsupported op appears.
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

    let mut ctx = Smt2Ctx::new();
    ctx.var_bounds = var_bounds;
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
            // Lazy logic acceptance: accept QF_BV / QF_AUFBV / QF_ABV / QF_UFBV / ALL headers!
            // Actual Array sorts, non-nullary UFs, or unsupported ops are rejected below.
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
                if !arg_sorts.is_empty() {
                    return Ok(unsupported_result(
                        t0,
                        &ctx,
                        dead_defs_sliced,
                        format!(
                            "uninterpreted function '{name}' with arity {} not supported",
                            arg_sorts.len()
                        ),
                    ));
                }
                match ctx.parse_sort(&items[3]) {
                    Ok(sort) => {
                        ctx.declare_var(name, sort);
                    }
                    Err(LowerError::Unsupported(u)) => {
                        return Ok(unsupported_result(t0, &ctx, dead_defs_sliced, u.0));
                    }
                    Err(LowerError::Parse(e)) => return Err(e),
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
                // Validate sort even on dead defs (catches Array return sorts cleanly).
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
                            if emit_cuts {
                                let is_bare_alias = items[4].sym().is_some();
                                let is_const = match &val {
                                    TermVal::Bool(s) => s.is_const(),
                                    TermVal::Bv(bv) => bv.bits.iter().all(|s| s.is_const()),
                                };
                                if !is_bare_alias && !is_const {
                                    let width = match sort {
                                        DeclSort::Bool => 0,
                                        DeclSort::BitVec(w) => w,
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
                    fraig_merges: 0,
                    fraig_const_merges: 0,
                    fraig_sat_checks: 0,
                    aig_nodes: ctx.solver.circuit.num_nodes(),
                    dead_defs_sliced,
                    cuts: Vec::new(),
                    cut_plan: Vec::new(),
                    reason: Some("timeout during parsing/lowering".to_string()),
                });
            }
        }
    }

    let _ = saw_check_sat;
    let aig_nodes = ctx.solver.circuit.num_nodes();
    if bounds_unsat {
        return Ok(Smt2SolveResult {
            status: SolveStatus::Unsat,
            elapsed_us: t0.elapsed().as_micros(),
            model: BTreeMap::new(),
            fraig_merges: 0,
            fraig_const_merges: 0,
            fraig_sat_checks: 0,
            aig_nodes,
            dead_defs_sliced,
            cuts: Vec::new(),
            cut_plan: Vec::new(),
            reason: None,
        });
    }
    let res = coi_partition_and_solve_mt(
        &ctx.solver.circuit,
        &ctx.assertions,
        deadline,
        enable_fraig,
        max_threads,
    );

    let model = if produce_model && res.status == SolveStatus::Sat {
        ctx.extract_model(&res.input_model)
    } else {
        BTreeMap::new()
    };

    let (cuts, cut_plan) = if emit_cuts && res.status == SolveStatus::Unsat && named_defs.len() >= 2
    {
        let c = discover_cut_lemmas(&ctx.solver.circuit, &named_defs, &top_goal_pairs);
        let plan = build_cut_plan(active_cmds, &c);
        (c, plan)
    } else {
        (Vec::new(), Vec::new())
    };

    Ok(Smt2SolveResult {
        status: res.status,
        elapsed_us: t0.elapsed().as_micros(),
        model,
        fraig_merges: res.merges,
        fraig_const_merges: res.const_merges,
        fraig_sat_checks: res.sat_checks,
        aig_nodes,
        dead_defs_sliced,
        cuts,
        cut_plan,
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

struct NamedDef {
    name: String,
    def_order: usize,
    width: usize,
    val: TermVal,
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
fn discover_cut_lemmas(
    circuit: &crate::aig::Circuit,
    named_defs: &[NamedDef],
    top_goal_pairs: &HashSet<(&str, &str)>,
) -> Vec<CutLemma> {
    let mut seeds: Vec<Signal> = Vec::new();
    for d in named_defs {
        match &d.val {
            TermVal::Bool(s) => seeds.push(*s),
            TermVal::Bv(bv) => seeds.extend_from_slice(&bv.bits),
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
    const MAX_CUTS: usize = 256;
    raw_cuts.truncate(MAX_CUTS);
    raw_cuts.into_iter().map(|(_, c)| c).collect()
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

/// Build a pruned, self-contained, symbol-substituted SMT-LIB2 cut plan `[lemma_0, ..., reduced_goal]`
/// from bottom-up untrusted cuts `cuts`.
///
/// Each emitted SMT-LIB2 script contains ONLY the minimal backward COI of its target `(lhs, rhs)`
/// with all earlier proved `rhs -> lhs` substitutions already applied, and any cut whose bodies
/// become syntactically identical after earlier substitutions is pruned for free!
/// Because every script is self-contained, an independent solver (Bitwuzla / Yices2) can verify
/// all scripts in parallel with zero trust in `pare-bv-sat`.
fn build_cut_plan(active_cmds: &[Sexp<'_>], cuts: &[CutLemma]) -> Vec<String> {
    if cuts.is_empty() {
        return Vec::new();
    }

    let mut decl_order: Vec<String> = Vec::new();
    let mut decl_cmds: HashMap<String, String> = HashMap::new();
    let mut macro_cmds: HashMap<String, (String, OwnedSexp)> = HashMap::new();
    let mut def_order: Vec<String> = Vec::new();
    let mut defs: HashMap<String, (OwnedSexp, OwnedSexp)> = HashMap::new();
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

    let mut subst: HashMap<String, String> = HashMap::new();
    let mut plan: Vec<String> = Vec::new();
    let empty_bound: HashSet<&str> = HashSet::new();

    for cut in cuts {
        let l = resolve_subst(&subst, &cut.lhs).to_string();
        let r = resolve_subst(&subst, &cut.rhs).to_string();
        if l == r {
            continue;
        }
        let (Some((_, body_l)), Some((_, body_r))) = (defs.get(&l), defs.get(&r)) else {
            continue;
        };
        let rew_l = subst_owned(body_l, &subst, &empty_bound);
        let rew_r = subst_owned(body_r, &subst, &empty_bound);
        if rew_l == rew_r {
            // Syntactically identical after earlier cuts — prune redundant lemma for free!
            subst.insert(r, l);
            continue;
        }

        // Emit minimal self-contained SMT-LIB2 sub-lemma for `(distinct l r)` under current `subst`.
        let goal = OwnedSexp::List(vec![
            OwnedSexp::Atom("distinct".to_string()),
            sym_to_owned_sexp(&l),
            sym_to_owned_sexp(&r),
        ]);
        let script = emit_minimal_smt2(
            &decl_order,
            &decl_cmds,
            &macro_cmds,
            &def_order,
            &defs,
            &subst,
            &pre_asserts,
            &[goal],
        );
        plan.push(script);
        subst.insert(r, l);
    }

    if plan.is_empty() {
        return Vec::new();
    }

    // Final reduced goal with ALL cut substitutions applied!
    let reduced_goals: Vec<OwnedSexp> = goal_asserts
        .iter()
        .map(|g| subst_owned(g, &subst, &empty_bound))
        .collect();
    let final_script = emit_minimal_smt2(
        &decl_order,
        &decl_cmds,
        &macro_cmds,
        &def_order,
        &defs,
        &subst,
        &pre_asserts,
        &reduced_goals,
    );
    plan.push(final_script);
    plan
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

fn sym_to_owned_sexp(s: &str) -> OwnedSexp {
    if is_bare_smt2_sym(s) {
        OwnedSexp::Atom(s.to_string())
    } else {
        OwnedSexp::Quoted(s.to_string())
    }
}

fn owned_sexp_to_smt2(s: &OwnedSexp) -> String {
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

fn unsupported_result(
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
    trivially_unsat: bool,
}

/// Persistent incremental `QF_BV` session that parses and bit-blasts a shared base DAG
/// once and serves hundreds/thousands of `(push)` / `(assert)` / `(check-sat)` / `(pop)`
/// queries reusing the same AXIG, Tseitin variables, and learned CDCL conflict clauses.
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
            self.ctx.solver.sat.add_unit(lit);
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
        let status = self
            .ctx
            .solver
            .sat
            .solve_with_assumptions_deadline(&assumps, None, deadline);
        let model = if produce_model && status == SolveStatus::Sat {
            self.extract_session_model()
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

    fn extract_session_model(&self) -> BTreeMap<String, ModelVal> {
        let mut out = BTreeMap::new();
        let eval_sig = |sig: Signal| -> bool {
            if let Some(b) = sig.const_bool() {
                return b;
            }
            if let Some(lit) = self.ctx.solver.lowerer.try_cached_lit(sig) {
                return self.ctx.solver.sat.lit_val(lit) == 1;
            }
            false
        };
        for (name, val) in &self.ctx.declared {
            match val {
                TermVal::Bool(s) => {
                    out.insert(name.clone(), ModelVal::Bool(eval_sig(*s)));
                }
                TermVal::Bv(bv) => {
                    let bits: Vec<bool> = bv.bits.iter().map(|&s| eval_sig(s)).collect();
                    out.insert(name.clone(), ModelVal::BvHex(bits_to_hex_string(&bits)));
                }
            }
        }
        out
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
                    if !arg_sorts.is_empty() {
                        self.unsupported_reason = Some(format!(
                            "uninterpreted function '{name}' with arity {} not supported",
                            arg_sorts.len()
                        ));
                        continue;
                    }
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

    /// Fast batch path for high-query-count loops (e.g. `walker compact` 2,048 queries on one DAG):
    /// pushes a temporary frame, asserts each query expression, solves incrementally reusing
    /// learned CDCL clauses, and pops cleanly.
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
}

impl Default for Smt2Session {
    fn default() -> Self {
        Self::new()
    }
}
