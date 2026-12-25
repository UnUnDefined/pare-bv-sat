//! Fast, zero-dependency `QF_BV` SMT-LIB2 reader and FRAIG-accelerated solver.
//!
//! Designed specifically for flat SSA SMT-LIB2 emitted by `UnUnDefined/pare`'s
//! `tools/pare_x86_core/solver.py` (`Printer`) as well as general Z3-printed `QF_BV`
//! queries (including arbitrary-width `1..=4096+` bit-vectors, `|quoted|` symbols,
//! `(_ bvN W)` constants exceeding `u64`, `#x`/`#b` literals, `define-fun`, `let`,
//! and strict SMT-LIB2 shift/division semantics).

use std::collections::{BTreeMap, HashMap};
use std::time::{Duration, Instant};

use crate::aig::{Gate, Signal, coi_partition_and_solve};
use crate::bv::{Bv, BvSolver, bits_to_hex_string};
use crate::sat::SolveStatus;

#[derive(Debug, Clone)]
pub enum ModelVal {
    Bool(bool),
    BvHex(String),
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

struct MacroDef<'a> {
    params: Vec<&'a str>,
    body: &'a Sexp<'a>,
}

struct Smt2Ctx<'a> {
    solver: BvSolver,
    /// Declared free variables (name -> TermVal) preserved for model extraction.
    declared: Vec<(String, TermVal)>,
    /// Global term environment (declared consts + 0-arg define-funs).
    globals: HashMap<&'a str, TermVal>,
    /// Parameterized define-fun macros.
    macros: HashMap<&'a str, MacroDef<'a>>,
    /// Lexical `let` / macro-parameter scopes.
    scopes: Vec<HashMap<&'a str, TermVal>>,
    assertions: Vec<Signal>,
}

impl<'a> Smt2Ctx<'a> {
    fn new() -> Self {
        Self {
            solver: BvSolver::new(64),
            declared: Vec::new(),
            globals: HashMap::new(),
            macros: HashMap::new(),
            scopes: Vec::new(),
            assertions: Vec::new(),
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

    fn parse_sort(&self, sexp: &Sexp<'a>) -> Result<DeclSort, LowerError> {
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

    fn declare_var(&mut self, name: &'a str, sort: DeclSort) {
        let val = match sort {
            DeclSort::Bool => TermVal::Bool(self.solver.circuit.new_input()),
            DeclSort::BitVec(w) => {
                let mut bits = Vec::with_capacity(w);
                for _ in 0..w {
                    bits.push(self.solver.circuit.new_input());
                }
                TermVal::Bv(Bv { bits })
            }
        };
        self.declared.push((name.to_string(), val.clone()));
        self.globals.insert(name, val);
    }

    fn lower_term(&mut self, sexp: &'a Sexp<'a>) -> Result<TermVal, LowerError> {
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
                        frame.insert(vname, val);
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
                if let Some(m) = self.macros.get(head) {
                    let params = m.params.clone();
                    let body = m.body;
                    if params.len() != args.len() {
                        return Err(LowerError::Parse(format!(
                            "macro '{head}' expects {} args, got {}",
                            params.len(),
                            args.len()
                        )));
                    }
                    let mut frame = HashMap::with_capacity(params.len());
                    for (p, a) in params.into_iter().zip(args.iter()) {
                        frame.insert(p, self.lower_term(a)?);
                    }
                    self.scopes.push(frame);
                    let res = self.lower_term(body);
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
        args: &'a [Sexp<'a>],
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
                Ok(TermVal::Bv(bv.extract(params[0], params[1])))
            }
            "zero_extend" => {
                if params.len() != 1 {
                    return Err(LowerError::Parse("zero_extend expects 1 param".to_string()));
                }
                Ok(TermVal::Bv(bv.zero_ext(params[0])))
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

    fn lower_op(&mut self, op: &str, args: &'a [Sexp<'a>]) -> Result<TermVal, LowerError> {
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
                        Ok(TermVal::Bv(self.solver.bv_ite(c, &tb, &eb)))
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
                let res = self.solver.bv_neg(a.as_bv()?);
                Ok(TermVal::Bv(res))
            }

            // --- Associative / Binary BV operators ---
            "bvadd" => self.fold_bv(args, |s, a, b| s.bv_add_carry(a, b, Signal::FALSE).0),
            "bvsub" => self.fold_bv(args, |s, a, b| s.bv_sub_borrow(a, b).0),
            "bvmul" => self.fold_bv(args, |s, a, b| s.bv_mul(a, b)),
            "bvand" => self.fold_bv(args, |s, a, b| s.bv_and(a, b)),
            "bvor" => self.fold_bv(args, |s, a, b| s.bv_or(a, b)),
            "bvxor" => self.fold_bv(args, |s, a, b| s.bv_xor(a, b)),
            "bvnand" => self.bin_bv(args, |s, a, b| s.bv_and(a, b).bit_not()),
            "bvnor" => self.bin_bv(args, |s, a, b| s.bv_or(a, b).bit_not()),
            "bvxnor" => self.bin_bv(args, |s, a, b| s.bv_xor(a, b).bit_not()),
            "bvudiv" => self.bin_bv(args, |s, a, b| s.bv_udiv_urem(a, b).0),
            "bvurem" => self.bin_bv(args, |s, a, b| s.bv_udiv_urem(a, b).1),
            "bvsdiv" => self.bin_bv(args, |s, a, b| s.bv_sdiv_srem(a, b).0),
            "bvsrem" => self.bin_bv(args, |s, a, b| s.bv_sdiv_srem(a, b).1),
            // Strict SMT-LIB2 shift semantics (`shift >= width => 0 / sign-fill`)!
            "bvshl" => self.bin_bv(args, |s, a, b| s.bv_shl_smt2(a, b)),
            "bvlshr" => self.bin_bv(args, |s, a, b| s.bv_lshr_smt2(a, b)),
            "bvashr" => self.bin_bv(args, |s, a, b| s.bv_ashr_smt2(a, b)),

            "bvcomp" => {
                if args.len() != 2 {
                    return Err(LowerError::Parse("bvcomp expects 2 args".to_string()));
                }
                let a = self.lower_term(&args[0])?;
                let b = self.lower_term(&args[1])?;
                let eq = self.solver.bv_eq(a.as_bv()?, b.as_bv()?);
                Ok(TermVal::Bv(Bv { bits: vec![eq] }))
            }
            "concat" => {
                if args.len() < 2 {
                    return Err(LowerError::Parse("concat expects >= 2 args".to_string()));
                }
                let mut acc = self.lower_term(&args[0])?.as_bv()?.clone();
                for a in &args[1..] {
                    let rhs = self.lower_term(a)?;
                    acc = Bv::concat(&acc, rhs.as_bv()?);
                }
                Ok(TermVal::Bv(acc))
            }

            // --- BV Comparisons ---
            "bvult" => self.cmp_bv(args, |s, a, b| s.bv_ult(a, b)),
            "bvule" => self.cmp_bv(args, |s, a, b| s.bv_ule(a, b)),
            "bvugt" => self.cmp_bv(args, |s, a, b| s.bv_ugt(a, b)),
            "bvuge" => self.cmp_bv(args, |s, a, b| s.bv_uge(a, b)),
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
                Ok(self.solver.bv_eq(ba, bb))
            }
            _ => Err(LowerError::Parse("equality sort mismatch".to_string())),
        }
    }

    fn fold_bv(
        &mut self,
        args: &'a [Sexp<'a>],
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
        args: &'a [Sexp<'a>],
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
        args: &'a [Sexp<'a>],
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
    let t0 = Instant::now();
    let deadline = if timeout_ms > 0 {
        Some(t0 + Duration::from_millis(timeout_ms))
    } else {
        None
    };

    let commands = parse_commands(smt2)?;
    let mut ctx = Smt2Ctx::new();
    let mut saw_check_sat = false;

    for cmd in &commands {
        let Some(items) = cmd.as_list() else {
            continue;
        };
        let Some(head) = items.first().and_then(Sexp::sym) else {
            continue;
        };
        match head {
            "set-logic" => {
                if let Some(logic) = items.get(1).and_then(Sexp::sym) {
                    if logic != "QF_BV" && logic != "ALL" {
                        return Ok(Smt2SolveResult {
                            status: SolveStatus::Unknown,
                            elapsed_us: t0.elapsed().as_micros(),
                            model: BTreeMap::new(),
                            fraig_merges: 0,
                            fraig_const_merges: 0,
                            fraig_sat_checks: 0,
                            aig_nodes: ctx.solver.circuit.num_nodes(),
                            reason: Some(format!("unsupported logic '{logic}' (QF_BV only)")),
                        });
                    }
                }
            }
            "set-option" | "set-info" | "get-model" | "get-value" | "exit" => {}
            "declare-const" => {
                if items.len() != 3 {
                    return Err("declare-const expects 2 args".to_string());
                }
                let name = items[1]
                    .sym()
                    .ok_or_else(|| "declare-const name must be symbol".to_string())?;
                match ctx.parse_sort(&items[2]) {
                    Ok(sort) => ctx.declare_var(name, sort),
                    Err(LowerError::Unsupported(u)) => {
                        return Ok(unsupported_result(t0, &ctx, u.0));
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
                        format!("uninterpreted function '{name}' with arity {} not supported", arg_sorts.len()),
                    ));
                }
                match ctx.parse_sort(&items[3]) {
                    Ok(sort) => ctx.declare_var(name, sort),
                    Err(LowerError::Unsupported(u)) => {
                        return Ok(unsupported_result(t0, &ctx, u.0));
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
                // Validate sort (catches Array return sorts cleanly).
                match ctx.parse_sort(&items[3]) {
                    Ok(_) => {}
                    Err(LowerError::Unsupported(u)) => {
                        return Ok(unsupported_result(t0, &ctx, u.0));
                    }
                    Err(LowerError::Parse(e)) => return Err(e),
                }
                if params_list.is_empty() {
                    // 0-arg SSA definition (hot path for `pare_x86_core/solver.py` Printer!):
                    // evaluate once and store directly in globals!
                    match ctx.lower_term(&items[4]) {
                        Ok(val) => {
                            ctx.globals.insert(name, val);
                        }
                        Err(LowerError::Unsupported(u)) => {
                            return Ok(unsupported_result(t0, &ctx, u.0));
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
                                .ok_or_else(|| "define-fun param name must be symbol".to_string())?,
                        );
                    }
                    ctx.macros.insert(
                        name,
                        MacroDef {
                            params: pnames,
                            body: &items[4],
                        },
                    );
                }
            }
            "assert" => {
                if items.len() != 2 {
                    return Err("assert expects 1 arg".to_string());
                }
                match ctx.lower_term(&items[1]) {
                    Ok(val) => {
                        let sig = val.as_bool()?;
                        ctx.assertions.push(sig);
                    }
                    Err(LowerError::Unsupported(u)) => {
                        return Ok(unsupported_result(t0, &ctx, u.0));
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
                    reason: Some("timeout during parsing/lowering".to_string()),
                });
            }
        }
    }

    let _ = saw_check_sat;
    let aig_nodes = ctx.solver.circuit.num_nodes();
    let res = coi_partition_and_solve(&ctx.solver.circuit, &ctx.assertions, deadline, enable_fraig);

    let model = if produce_model && res.status == SolveStatus::Sat {
        ctx.extract_model(&res.input_model)
    } else {
        BTreeMap::new()
    };

    Ok(Smt2SolveResult {
        status: res.status,
        elapsed_us: t0.elapsed().as_micros(),
        model,
        fraig_merges: res.merges,
        fraig_const_merges: res.const_merges,
        fraig_sat_checks: res.sat_checks,
        aig_nodes,
        reason: if res.status == SolveStatus::Unknown {
            Some("timeout".to_string())
        } else {
            None
        },
    })
}

fn unsupported_result(t0: Instant, ctx: &Smt2Ctx<'_>, reason: String) -> Smt2SolveResult {
    Smt2SolveResult {
        status: SolveStatus::Unknown,
        elapsed_us: t0.elapsed().as_micros(),
        model: BTreeMap::new(),
        fraig_merges: 0,
        fraig_const_merges: 0,
        fraig_sat_checks: 0,
        aig_nodes: ctx.solver.circuit.num_nodes(),
        reason: Some(reason),
    }
}
