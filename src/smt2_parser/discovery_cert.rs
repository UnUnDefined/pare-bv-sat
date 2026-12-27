//! Opt-in `EVIS-CERT-v1` LRAT certification for discovery RPCs:
//! - `abduce_guard`:     certifies `UNSAT(base && guard && bad)`
//! - `abduce_invariant`: certifies all 3 inductive obligations:
//!   - `init`:           `UNSAT(base && init && !I)`
//!   - `inductive`:      `UNSAT(base && I && !exit && step && !I')`
//!   - `safety`:         `UNSAT(base && I && bad)`
//! - `cegis_synth`:      certifies `UNSAT(precond && (sketch(params, inputs) != spec(inputs)))`
//!                       (or predicate mode `UNSAT(precond && !spec(params, inputs))`,
//!                       plus `param_constraints(params)` when present).
//!
//! Emits 100% standard `EVBD` v1 slabs and `EVIS-CERT-v1` binary LRAT proofs verified directly
//! by the standalone `evis-cert-check` micro-checker with **+0 new proof rules**.

use super::*;
use crate::bindag::{
    EvbdBuilder, OP_AND, OP_BADD, OP_BAND, OP_BASHR, OP_BCOMP, OP_BLSHR, OP_BMUL, OP_BNAND,
    OP_BNEG, OP_BNOR, OP_BNOT, OP_BOR, OP_BREDAND, OP_BREDOR, OP_BSDIV, OP_BSHL, OP_BSMOD,
    OP_BSREM, OP_BSUB, OP_BUDIV, OP_BUREM, OP_BXNOR, OP_BXOR, OP_CONCAT, OP_DISTINCT, OP_EQ,
    OP_EXT_ROTATE_LEFT, OP_EXT_ROTATE_RIGHT, OP_EXTRACT, OP_IMPLIES, OP_ITE, OP_NOT, OP_OR,
    OP_REPEAT, OP_ROTATE_LEFT, OP_ROTATE_RIGHT, OP_SGEQ, OP_SGT, OP_SIGN_EXT, OP_SLEQ, OP_SLT,
    OP_UGEQ, OP_UGT, OP_ULEQ, OP_ULT, OP_XOR, OP_ZERO_EXT, SORT_BOOL, SORT_BV,
};
use crate::bv_cert::{CertOutcome, solve_evbd_certified};
use crate::lrat::{bytes_to_hex, sha256_bytes};

/// Certified proof artifact for a single `QF_BV` UNSAT obligation:
/// pairs the exact `EVBD` v1 query slab with its `EVIS-CERT-v1` certification outcome.
#[derive(Debug, Clone)]
pub struct ObligationCert {
    pub evbd_slab: Vec<u8>,
    pub evbd_sha256_hex: String,
    pub outcome: CertOutcome,
}

impl ObligationCert {
    pub fn unsupported(reason: impl Into<String>) -> Self {
        Self {
            evbd_slab: Vec::new(),
            evbd_sha256_hex: String::new(),
            outcome: CertOutcome::Unsupported(reason.into()),
        }
    }

    pub fn timeout() -> Self {
        Self {
            evbd_slab: Vec::new(),
            evbd_sha256_hex: String::new(),
            outcome: CertOutcome::Timeout,
        }
    }

    pub fn budget_exceeded(reason: impl Into<String>) -> Self {
        Self {
            evbd_slab: Vec::new(),
            evbd_sha256_hex: String::new(),
            outcome: CertOutcome::BudgetExceeded(reason.into()),
        }
    }
}

/// Certification bundle for all 3 inductive obligations of `abduce_invariant`.
#[derive(Debug, Clone)]
pub struct InvariantCertBundle {
    pub init: ObligationCert,
    pub inductive: ObligationCert,
    pub safety: ObligationCert,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum EvbdSort {
    Bool,
    Bv(u16),
}

impl EvbdSort {
    #[inline]
    fn sort_kind(self) -> u8 {
        match self {
            EvbdSort::Bool => SORT_BOOL,
            EvbdSort::Bv(_) => SORT_BV,
        }
    }

    #[inline]
    fn width(self) -> u16 {
        match self {
            EvbdSort::Bool => 1,
            EvbdSort::Bv(w) => w,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct EvbdVal {
    id: u32,
    sort: EvbdSort,
}

impl EvbdVal {
    fn as_bool(self) -> Result<u32, EvbdLowerErr> {
        match self.sort {
            EvbdSort::Bool => Ok(self.id),
            EvbdSort::Bv(_) => Err(EvbdLowerErr::Parse("expected Bool term".to_string())),
        }
    }

    fn as_bv(self) -> Result<(u32, u16), EvbdLowerErr> {
        match self.sort {
            EvbdSort::Bv(w) => Ok((self.id, w)),
            EvbdSort::Bool => Err(EvbdLowerErr::Parse("expected BitVec term".to_string())),
        }
    }
}

enum EvbdLowerErr {
    Parse(String),
    Unsupported(String),
}

impl From<String> for EvbdLowerErr {
    fn from(s: String) -> Self {
        EvbdLowerErr::Parse(s)
    }
}

/// Pure `QF_BV` SMT-LIB2 -> `EVBD` v1 lowering engine with structural DAG hash-consing,
/// parallel `let`, 0-arg & parameterized `define-fun` macros, and capture-avoiding lexical scopes.
#[derive(Clone)]
struct Smt2EvbdLowerer {
    builder: EvbdBuilder,
    globals: HashMap<String, EvbdVal>,
    scopes: Vec<HashMap<String, EvbdVal>>,
    macros: HashMap<String, MacroDef>,
    roots: Vec<u32>,
    true_id: Option<u32>,
    false_id: Option<u32>,
    bnum_cache: HashMap<(u16, u64), u32>,
    unary_cache: HashMap<(u8, u8, u16, u32, u32), u32>,
    binary_cache: HashMap<(u8, u8, u16, u32, u32), u32>,
}

impl Smt2EvbdLowerer {
    fn new() -> Self {
        Self {
            builder: EvbdBuilder::new(),
            globals: HashMap::new(),
            scopes: Vec::new(),
            macros: HashMap::new(),
            roots: Vec::new(),
            true_id: None,
            false_id: None,
            bnum_cache: HashMap::new(),
            unary_cache: HashMap::new(),
            binary_cache: HashMap::new(),
        }
    }

    fn mk_bool(&mut self, v: bool) -> u32 {
        if v {
            if let Some(id) = self.true_id {
                id
            } else {
                let id = self.builder.bool_const(true);
                self.true_id = Some(id);
                id
            }
        } else if let Some(id) = self.false_id {
            id
        } else {
            let id = self.builder.bool_const(false);
            self.false_id = Some(id);
            id
        }
    }

    fn mk_unary(&mut self, op: u8, sort: EvbdSort, child: u32, param: u32) -> EvbdVal {
        let sk = sort.sort_kind();
        let w = sort.width();
        let key = (op, sk, w, child, param);
        let id = if let Some(&cached) = self.unary_cache.get(&key) {
            cached
        } else {
            let id = self.builder.unary(op, sk, w, child, param);
            self.unary_cache.insert(key, id);
            id
        };
        EvbdVal { id, sort }
    }

    fn mk_binary(&mut self, op: u8, sort: EvbdSort, a: u32, b: u32) -> EvbdVal {
        let sk = sort.sort_kind();
        let w = sort.width();
        let key = (op, sk, w, a, b);
        let id = if let Some(&cached) = self.binary_cache.get(&key) {
            cached
        } else {
            let id = self.builder.binary(op, sk, w, a, b);
            self.binary_cache.insert(key, id);
            id
        };
        EvbdVal { id, sort }
    }

    fn mk_nary(&mut self, op: u8, sort: EvbdSort, args: &[u32]) -> EvbdVal {
        debug_assert!(!args.is_empty());
        if args.len() == 2 {
            return self.mk_binary(op, sort, args[0], args[1]);
        }
        let id = self
            .builder
            .nary(op, sort.sort_kind(), sort.width(), 0, args);
        EvbdVal { id, sort }
    }

    fn mk_not(&mut self, child: u32) -> u32 {
        self.mk_unary(OP_NOT, EvbdSort::Bool, child, 0).id
    }

    fn mk_and_list(&mut self, ids: &[u32]) -> u32 {
        match ids.len() {
            0 => self.mk_bool(true),
            1 => ids[0],
            _ => self.mk_nary(OP_AND, EvbdSort::Bool, ids).id,
        }
    }

    fn mk_bv_const(&mut self, bv: &Bv) -> Result<EvbdVal, EvbdLowerErr> {
        let w = bv.width();
        if w == 0 {
            return Err(EvbdLowerErr::Parse("BitVec width must be >= 1".to_string()));
        }
        if w > u16::MAX as usize {
            return Err(EvbdLowerErr::Unsupported(format!(
                "BitVec width {w} exceeds EVBD u16 maximum (65535)"
            )));
        }
        let w16 = w as u16;
        if let Some(v) = bv.as_const() {
            let id = if let Some(&cached) = self.bnum_cache.get(&(w16, v)) {
                cached
            } else {
                let id = self.builder.bv_u64(v, w16);
                self.bnum_cache.insert((w16, v), id);
                id
            };
            return Ok(EvbdVal {
                id,
                sort: EvbdSort::Bv(w16),
            });
        }
        let bits = bv
            .as_const_bits()
            .ok_or_else(|| EvbdLowerErr::Parse("expected constant BitVec".to_string()))?;
        let nbytes = w.div_ceil(8);
        let mut le = vec![0u8; nbytes];
        for (k, &b) in bits.iter().enumerate() {
            if b {
                le[k >> 3] |= 1u8 << (k & 7);
            }
        }
        let id = self.builder.bv_wide(&le, w16);
        Ok(EvbdVal {
            id,
            sort: EvbdSort::Bv(w16),
        })
    }

    fn mk_model_val(&mut self, mv: &ModelVal, width: usize) -> Result<EvbdVal, EvbdLowerErr> {
        match (mv, width) {
            (ModelVal::Bool(b), 0) => Ok(EvbdVal {
                id: self.mk_bool(*b),
                sort: EvbdSort::Bool,
            }),
            (ModelVal::BvHex(hex), w) if w >= 1 => {
                let tv = parse_const_term_val(hex, w)?;
                match tv {
                    TermVal::Bv(bv) => self.mk_bv_const(&bv),
                    _ => Err(EvbdLowerErr::Parse("expected BitVec constant".to_string())),
                }
            }
            _ => Err(EvbdLowerErr::Parse(format!(
                "model value {mv:?} does not match width {width}"
            ))),
        }
    }

    fn lookup(&self, name: &str) -> Option<EvbdVal> {
        for scope in self.scopes.iter().rev() {
            if let Some(&v) = scope.get(name) {
                return Some(v);
            }
        }
        self.globals.get(name).copied()
    }

    fn parse_sort(&self, sexp: &Sexp<'_>) -> Result<EvbdSort, EvbdLowerErr> {
        match sexp {
            Sexp::Atom("Bool") | Sexp::Quoted("Bool") => Ok(EvbdSort::Bool),
            Sexp::List(items)
                if items.len() == 3
                    && items[0].sym() == Some("_")
                    && items[1].sym() == Some("BitVec") =>
            {
                let w: usize = items[2]
                    .sym()
                    .ok_or_else(|| "expected BitVec width numeral".to_string())?
                    .parse()
                    .map_err(|_| "invalid BitVec width".to_string())?;
                if w == 0 {
                    return Err(EvbdLowerErr::Parse("BitVec width must be >= 1".to_string()));
                }
                if w > u16::MAX as usize {
                    return Err(EvbdLowerErr::Unsupported(format!(
                        "BitVec width {w} exceeds EVBD u16 maximum (65535)"
                    )));
                }
                Ok(EvbdSort::Bv(w as u16))
            }
            Sexp::List(items) if items.first().and_then(Sexp::sym) == Some("Array") => {
                Err(EvbdLowerErr::Unsupported(
                    "Array sort is outside the certified pure QF_BV fragment".to_string(),
                ))
            }
            other => Err(EvbdLowerErr::Unsupported(format!(
                "sort {other:?} is outside the certified pure QF_BV fragment"
            ))),
        }
    }

    fn declare_var(&mut self, name: &str, sort: EvbdSort) -> EvbdVal {
        let id = match sort {
            EvbdSort::Bool => self.builder.sym_bool(name),
            EvbdSort::Bv(w) => self.builder.sym_bv(name, w),
        };
        let val = EvbdVal { id, sort };
        self.globals.insert(name.to_string(), val);
        val
    }

    fn exec_decl_or_def(&mut self, cmd: &Sexp<'_>) -> Result<(), EvbdLowerErr> {
        let items = cmd
            .as_list()
            .ok_or_else(|| "expected SMT-LIB2 command list".to_string())?;
        let head = items
            .first()
            .and_then(Sexp::sym)
            .ok_or_else(|| "expected command head symbol".to_string())?;
        match head {
            "set-logic" | "set-option" | "set-info" => Ok(()),
            "declare-const" => {
                if items.len() != 3 {
                    return Err(EvbdLowerErr::Parse(
                        "declare-const expects 2 args".to_string(),
                    ));
                }
                let name = items[1]
                    .sym()
                    .ok_or_else(|| "declare-const name must be symbol".to_string())?;
                let sort = self.parse_sort(&items[2])?;
                self.declare_var(name, sort);
                Ok(())
            }
            "declare-fun" => {
                if items.len() != 4 {
                    return Err(EvbdLowerErr::Parse(
                        "declare-fun expects 3 args".to_string(),
                    ));
                }
                let name = items[1]
                    .sym()
                    .ok_or_else(|| "declare-fun name must be symbol".to_string())?;
                let arg_sorts = items[2]
                    .as_list()
                    .ok_or_else(|| "declare-fun arg sorts must be list".to_string())?;
                if !arg_sorts.is_empty() {
                    return Err(EvbdLowerErr::Unsupported(format!(
                        "uninterpreted function '{name}' is outside the certified pure QF_BV fragment"
                    )));
                }
                let ret_sort = self.parse_sort(&items[3])?;
                self.declare_var(name, ret_sort);
                Ok(())
            }
            "define-fun" => {
                if items.len() != 5 {
                    return Err(EvbdLowerErr::Parse(
                        "define-fun expects 4 args".to_string(),
                    ));
                }
                let name = items[1]
                    .sym()
                    .ok_or_else(|| "define-fun name must be symbol".to_string())?;
                let params_list = items[2]
                    .as_list()
                    .ok_or_else(|| "define-fun params must be list".to_string())?;
                let ret_sort = self.parse_sort(&items[3])?;
                if params_list.is_empty() {
                    let val = self.lower_term(&items[4])?;
                    if val.sort != ret_sort {
                        return Err(EvbdLowerErr::Parse(format!(
                            "define-fun '{name}' body sort mismatch"
                        )));
                    }
                    self.globals.insert(name.to_string(), val);
                } else {
                    let mut pnames = Vec::with_capacity(params_list.len());
                    for p in params_list {
                        let pair = p
                            .as_list()
                            .ok_or_else(|| "define-fun param must be (name sort)".to_string())?;
                        if pair.len() != 2 {
                            return Err(EvbdLowerErr::Parse(
                                "define-fun param must have 2 elements".to_string(),
                            ));
                        }
                        let _ = self.parse_sort(&pair[1])?;
                        pnames.push(
                            pair[0]
                                .sym()
                                .ok_or_else(|| "define-fun param name must be symbol".to_string())?
                                .to_string(),
                        );
                    }
                    self.macros.insert(
                        name.to_string(),
                        MacroDef {
                            params: pnames,
                            body: OwnedSexp::from_sexp(&items[4]),
                        },
                    );
                }
                Ok(())
            }
            "assert" => {
                if items.len() != 2 {
                    return Err(EvbdLowerErr::Parse("assert expects 1 arg".to_string()));
                }
                let b = self.lower_term(&items[1])?.as_bool()?;
                self.roots.push(b);
                Ok(())
            }
            other => Err(EvbdLowerErr::Parse(format!(
                "unsupported command '{other}' in certified obligation"
            ))),
        }
    }

    fn exec_commands(&mut self, cmds: &[Sexp<'_>]) -> Result<(), EvbdLowerErr> {
        for cmd in cmds {
            self.exec_decl_or_def(cmd)?;
        }
        Ok(())
    }

    fn lower_constraint_list(&mut self, cmds: &[Sexp<'_>]) -> Result<Vec<u32>, EvbdLowerErr> {
        let mut out = Vec::with_capacity(cmds.len());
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
            out.push(self.lower_term(expr)?.as_bool()?);
        }
        Ok(out)
    }

    fn lower_term(&mut self, sexp: &Sexp<'_>) -> Result<EvbdVal, EvbdLowerErr> {
        match sexp {
            Sexp::Atom("true") => Ok(EvbdVal {
                id: self.mk_bool(true),
                sort: EvbdSort::Bool,
            }),
            Sexp::Atom("false") => Ok(EvbdVal {
                id: self.mk_bool(false),
                sort: EvbdSort::Bool,
            }),
            Sexp::Atom(s) if s.starts_with("#x") => {
                let bv = Bv::from_hex_str(&s[2..])?;
                self.mk_bv_const(&bv)
            }
            Sexp::Atom(s) if s.starts_with("#b") => {
                let bv = Bv::from_bin_str(&s[2..])?;
                self.mk_bv_const(&bv)
            }
            Sexp::Atom(s) | Sexp::Quoted(s) => self
                .lookup(s)
                .ok_or_else(|| EvbdLowerErr::Parse(format!("unbound symbol '{s}'"))),
            Sexp::List(items) => {
                if items.is_empty() {
                    return Err(EvbdLowerErr::Parse("empty term list".to_string()));
                }

                // Indexed bit-vector constant `(_ bvN W)`
                if items.len() == 3 && items[0].sym() == Some("_") {
                    if let Some(bv_tok) = items[1].sym() {
                        if let Some(dec) = bv_tok.strip_prefix("bv") {
                            if !dec.is_empty() && dec.bytes().all(|b| b.is_ascii_digit()) {
                                let w: usize = items[2]
                                    .sym()
                                    .ok_or_else(|| "expected width in (_ bvN W)".to_string())?
                                    .parse()
                                    .map_err(|_| "invalid width in (_ bvN W)".to_string())?;
                                if w == 0 {
                                    return Err(EvbdLowerErr::Parse(
                                        "BitVec width must be >= 1".to_string(),
                                    ));
                                }
                                if w > u16::MAX as usize {
                                    return Err(EvbdLowerErr::Unsupported(format!(
                                        "BitVec width {w} exceeds EVBD u16 maximum (65535)"
                                    )));
                                }
                                let bv = Bv::from_decimal_str(dec, w)?;
                                return self.mk_bv_const(&bv);
                            }
                        }
                    }
                }

                // Parallel `(let ((v1 e1) ...) body)`
                if items[0].sym() == Some("let") {
                    if items.len() != 3 {
                        return Err(EvbdLowerErr::Parse("let expects 2 arguments".to_string()));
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
                            return Err(EvbdLowerErr::Parse(
                                "let binding must have 2 items".to_string(),
                            ));
                        }
                        let vname = pair[0]
                            .sym()
                            .ok_or_else(|| "let binding name must be symbol".to_string())?;
                        let val = self.lower_term(&pair[1])?;
                        frame.insert(vname.to_string(), val);
                    }
                    self.scopes.push(frame);
                    let res = self.lower_term(&items[2]);
                    self.scopes.pop();
                    return res;
                }

                // Indexed operator `((_ op p1 ...) arg)`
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

                if let Some(m) = self.macros.get(head).cloned() {
                    if m.params.len() != args.len() {
                        return Err(EvbdLowerErr::Parse(format!(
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
    ) -> Result<EvbdVal, EvbdLowerErr> {
        if args.len() != 1 {
            return Err(EvbdLowerErr::Parse(format!(
                "indexed op '{op}' expects 1 argument, got {}",
                args.len()
            )));
        }
        let val = self.lower_term(&args[0])?;
        let (cid, cw) = val.as_bv()?;
        match op {
            "extract" => {
                if params.len() != 2 {
                    return Err(EvbdLowerErr::Parse("extract expects 2 params".to_string()));
                }
                let hi = params[0];
                let lo = params[1];
                if hi < lo || hi >= cw as usize {
                    return Err(EvbdLowerErr::Parse(format!(
                        "invalid extract params [{hi}, {lo}] for width {cw}"
                    )));
                }
                let out_w = (hi - lo + 1) as u16;
                let param = ((hi as u32) << 16) | (lo as u32);
                Ok(self.mk_unary(OP_EXTRACT, EvbdSort::Bv(out_w), cid, param))
            }
            "zero_extend" => {
                if params.len() != 1 {
                    return Err(EvbdLowerErr::Parse(
                        "zero_extend expects 1 param".to_string(),
                    ));
                }
                let pad = params[0];
                if pad == 0 {
                    return Ok(val);
                }
                let out_w = (cw as usize).checked_add(pad).ok_or_else(|| {
                    EvbdLowerErr::Unsupported("zero_extend width overflow".to_string())
                })?;
                if out_w > u16::MAX as usize {
                    return Err(EvbdLowerErr::Unsupported(format!(
                        "zero_extend output width {out_w} exceeds EVBD u16 maximum (65535)"
                    )));
                }
                Ok(self.mk_unary(OP_ZERO_EXT, EvbdSort::Bv(out_w as u16), cid, pad as u32))
            }
            "sign_extend" => {
                if params.len() != 1 {
                    return Err(EvbdLowerErr::Parse(
                        "sign_extend expects 1 param".to_string(),
                    ));
                }
                let pad = params[0];
                if pad == 0 {
                    return Ok(val);
                }
                let out_w = (cw as usize).checked_add(pad).ok_or_else(|| {
                    EvbdLowerErr::Unsupported("sign_extend width overflow".to_string())
                })?;
                if out_w > u16::MAX as usize {
                    return Err(EvbdLowerErr::Unsupported(format!(
                        "sign_extend output width {out_w} exceeds EVBD u16 maximum (65535)"
                    )));
                }
                Ok(self.mk_unary(OP_SIGN_EXT, EvbdSort::Bv(out_w as u16), cid, pad as u32))
            }
            "repeat" => {
                if params.len() != 1 || params[0] == 0 {
                    return Err(EvbdLowerErr::Parse(
                        "repeat expects 1 param >= 1".to_string(),
                    ));
                }
                let k = params[0];
                if k == 1 {
                    return Ok(val);
                }
                let out_w = (cw as usize).checked_mul(k).ok_or_else(|| {
                    EvbdLowerErr::Unsupported("repeat width overflow".to_string())
                })?;
                if out_w > u16::MAX as usize {
                    return Err(EvbdLowerErr::Unsupported(format!(
                        "repeat output width {out_w} exceeds EVBD u16 maximum (65535)"
                    )));
                }
                Ok(self.mk_unary(OP_REPEAT, EvbdSort::Bv(out_w as u16), cid, k as u32))
            }
            "rotate_left" => {
                if params.len() != 1 {
                    return Err(EvbdLowerErr::Parse(
                        "rotate_left expects 1 param".to_string(),
                    ));
                }
                let r = (params[0] % (cw as usize)) as u32;
                if r == 0 {
                    return Ok(val);
                }
                Ok(self.mk_unary(OP_ROTATE_LEFT, EvbdSort::Bv(cw), cid, r))
            }
            "rotate_right" => {
                if params.len() != 1 {
                    return Err(EvbdLowerErr::Parse(
                        "rotate_right expects 1 param".to_string(),
                    ));
                }
                let r = (params[0] % (cw as usize)) as u32;
                if r == 0 {
                    return Ok(val);
                }
                Ok(self.mk_unary(OP_ROTATE_RIGHT, EvbdSort::Bv(cw), cid, r))
            }
            other => Err(EvbdLowerErr::Unsupported(format!(
                "indexed op '{other}' is outside the certified pure QF_BV fragment"
            ))),
        }
    }

    fn lower_nary_bv(&mut self, op: u8, args: &[Sexp<'_>]) -> Result<EvbdVal, EvbdLowerErr> {
        if args.len() < 2 {
            return Err(EvbdLowerErr::Parse("BV op expects >= 2 args".to_string()));
        }
        let mut ids = Vec::with_capacity(args.len());
        let (first_id, w) = self.lower_term(&args[0])?.as_bv()?;
        ids.push(first_id);
        for a in &args[1..] {
            let (id, aw) = self.lower_term(a)?.as_bv()?;
            if aw != w {
                return Err(EvbdLowerErr::Parse("BV operand width mismatch".to_string()));
            }
            ids.push(id);
        }
        Ok(self.mk_nary(op, EvbdSort::Bv(w), &ids))
    }

    fn lower_binary_bv(&mut self, op: u8, args: &[Sexp<'_>]) -> Result<EvbdVal, EvbdLowerErr> {
        if args.len() != 2 {
            return Err(EvbdLowerErr::Parse(
                "binary BV op expects 2 args".to_string(),
            ));
        }
        let (a, wa) = self.lower_term(&args[0])?.as_bv()?;
        let (b, wb) = self.lower_term(&args[1])?.as_bv()?;
        if wa != wb {
            return Err(EvbdLowerErr::Parse("BV operand width mismatch".to_string()));
        }
        Ok(self.mk_binary(op, EvbdSort::Bv(wa), a, b))
    }

    fn lower_cmp_bv(&mut self, op: u8, args: &[Sexp<'_>]) -> Result<EvbdVal, EvbdLowerErr> {
        if args.len() != 2 {
            return Err(EvbdLowerErr::Parse(
                "BV comparison expects 2 args".to_string(),
            ));
        }
        let (a, wa) = self.lower_term(&args[0])?.as_bv()?;
        let (b, wb) = self.lower_term(&args[1])?.as_bv()?;
        if wa != wb {
            return Err(EvbdLowerErr::Parse(
                "BV comparison width mismatch".to_string(),
            ));
        }
        Ok(self.mk_binary(op, EvbdSort::Bool, a, b))
    }

    fn lower_op(&mut self, op: &str, args: &[Sexp<'_>]) -> Result<EvbdVal, EvbdLowerErr> {
        match op {
            "not" => {
                if args.len() != 1 {
                    return Err(EvbdLowerErr::Parse("not expects 1 arg".to_string()));
                }
                let a = self.lower_term(&args[0])?.as_bool()?;
                Ok(EvbdVal {
                    id: self.mk_not(a),
                    sort: EvbdSort::Bool,
                })
            }
            "and" => {
                if args.is_empty() {
                    return Ok(EvbdVal {
                        id: self.mk_bool(true),
                        sort: EvbdSort::Bool,
                    });
                }
                let mut ids = Vec::with_capacity(args.len());
                for a in args {
                    ids.push(self.lower_term(a)?.as_bool()?);
                }
                Ok(EvbdVal {
                    id: self.mk_and_list(&ids),
                    sort: EvbdSort::Bool,
                })
            }
            "or" => {
                if args.is_empty() {
                    return Ok(EvbdVal {
                        id: self.mk_bool(false),
                        sort: EvbdSort::Bool,
                    });
                }
                let mut ids = Vec::with_capacity(args.len());
                for a in args {
                    ids.push(self.lower_term(a)?.as_bool()?);
                }
                if ids.len() == 1 {
                    return Ok(EvbdVal {
                        id: ids[0],
                        sort: EvbdSort::Bool,
                    });
                }
                Ok(self.mk_nary(OP_OR, EvbdSort::Bool, &ids))
            }
            "xor" => {
                if args.is_empty() {
                    return Ok(EvbdVal {
                        id: self.mk_bool(false),
                        sort: EvbdSort::Bool,
                    });
                }
                let mut ids = Vec::with_capacity(args.len());
                for a in args {
                    ids.push(self.lower_term(a)?.as_bool()?);
                }
                if ids.len() == 1 {
                    return Ok(EvbdVal {
                        id: ids[0],
                        sort: EvbdSort::Bool,
                    });
                }
                Ok(self.mk_nary(OP_XOR, EvbdSort::Bool, &ids))
            }
            "=>" => {
                if args.len() < 2 {
                    return Err(EvbdLowerErr::Parse("=> expects >= 2 args".to_string()));
                }
                let mut ids = Vec::with_capacity(args.len());
                for a in args {
                    ids.push(self.lower_term(a)?.as_bool()?);
                }
                Ok(self.mk_nary(OP_IMPLIES, EvbdSort::Bool, &ids))
            }
            "=" | "distinct" => {
                if args.len() < 2 {
                    return Err(EvbdLowerErr::Parse(format!("{op} expects >= 2 args")));
                }
                let first = self.lower_term(&args[0])?;
                let mut ids = Vec::with_capacity(args.len());
                ids.push(first.id);
                for a in &args[1..] {
                    let v = self.lower_term(a)?;
                    if v.sort != first.sort {
                        return Err(EvbdLowerErr::Parse(format!("{op} sort mismatch")));
                    }
                    ids.push(v.id);
                }
                let code = if op == "=" { OP_EQ } else { OP_DISTINCT };
                Ok(self.mk_nary(code, EvbdSort::Bool, &ids))
            }
            "ite" => {
                if args.len() != 3 {
                    return Err(EvbdLowerErr::Parse("ite expects 3 args".to_string()));
                }
                let c = self.lower_term(&args[0])?.as_bool()?;
                let t = self.lower_term(&args[1])?;
                let e = self.lower_term(&args[2])?;
                if t.sort != e.sort {
                    return Err(EvbdLowerErr::Parse("ite branch sort mismatch".to_string()));
                }
                Ok(self.mk_nary(OP_ITE, t.sort, &[c, t.id, e.id]))
            }
            "bvnot" => {
                if args.len() != 1 {
                    return Err(EvbdLowerErr::Parse("bvnot expects 1 arg".to_string()));
                }
                let (a, w) = self.lower_term(&args[0])?.as_bv()?;
                Ok(self.mk_unary(OP_BNOT, EvbdSort::Bv(w), a, 0))
            }
            "bvneg" => {
                if args.len() != 1 {
                    return Err(EvbdLowerErr::Parse("bvneg expects 1 arg".to_string()));
                }
                let (a, w) = self.lower_term(&args[0])?.as_bv()?;
                Ok(self.mk_unary(OP_BNEG, EvbdSort::Bv(w), a, 0))
            }
            "bvredor" => {
                if args.len() != 1 {
                    return Err(EvbdLowerErr::Parse("bvredor expects 1 arg".to_string()));
                }
                let (a, _) = self.lower_term(&args[0])?.as_bv()?;
                Ok(self.mk_unary(OP_BREDOR, EvbdSort::Bv(1), a, 0))
            }
            "bvredand" => {
                if args.len() != 1 {
                    return Err(EvbdLowerErr::Parse("bvredand expects 1 arg".to_string()));
                }
                let (a, _) = self.lower_term(&args[0])?.as_bv()?;
                Ok(self.mk_unary(OP_BREDAND, EvbdSort::Bv(1), a, 0))
            }
            "bvadd" => self.lower_nary_bv(OP_BADD, args),
            "bvsub" => self.lower_nary_bv(OP_BSUB, args),
            "bvmul" => self.lower_nary_bv(OP_BMUL, args),
            "bvand" => self.lower_nary_bv(OP_BAND, args),
            "bvor" => self.lower_nary_bv(OP_BOR, args),
            "bvxor" => self.lower_nary_bv(OP_BXOR, args),
            "bvnand" => self.lower_binary_bv(OP_BNAND, args),
            "bvnor" => self.lower_binary_bv(OP_BNOR, args),
            "bvxnor" => self.lower_binary_bv(OP_BXNOR, args),
            "bvudiv" => self.lower_binary_bv(OP_BUDIV, args),
            "bvurem" => self.lower_binary_bv(OP_BUREM, args),
            "bvsdiv" => self.lower_binary_bv(OP_BSDIV, args),
            "bvsrem" => self.lower_binary_bv(OP_BSREM, args),
            "bvsmod" => self.lower_binary_bv(OP_BSMOD, args),
            "bvshl" => self.lower_binary_bv(OP_BSHL, args),
            "bvlshr" => self.lower_binary_bv(OP_BLSHR, args),
            "bvashr" => self.lower_binary_bv(OP_BASHR, args),
            "ext_rotate_left" => self.lower_binary_bv(OP_EXT_ROTATE_LEFT, args),
            "ext_rotate_right" => self.lower_binary_bv(OP_EXT_ROTATE_RIGHT, args),
            "bvcomp" => {
                if args.len() != 2 {
                    return Err(EvbdLowerErr::Parse("bvcomp expects 2 args".to_string()));
                }
                let (a, wa) = self.lower_term(&args[0])?.as_bv()?;
                let (b, wb) = self.lower_term(&args[1])?.as_bv()?;
                if wa != wb {
                    return Err(EvbdLowerErr::Parse("bvcomp width mismatch".to_string()));
                }
                Ok(self.mk_binary(OP_BCOMP, EvbdSort::Bv(1), a, b))
            }
            "concat" => {
                if args.len() < 2 {
                    return Err(EvbdLowerErr::Parse("concat expects >= 2 args".to_string()));
                }
                let mut ids = Vec::with_capacity(args.len());
                let mut sum_w = 0usize;
                for a in args {
                    let (id, w) = self.lower_term(a)?.as_bv()?;
                    sum_w = sum_w.saturating_add(w as usize);
                    ids.push(id);
                }
                if sum_w > u16::MAX as usize {
                    return Err(EvbdLowerErr::Unsupported(format!(
                        "concat output width {sum_w} exceeds EVBD u16 maximum (65535)"
                    )));
                }
                Ok(self.mk_nary(OP_CONCAT, EvbdSort::Bv(sum_w as u16), &ids))
            }
            "bvult" => self.lower_cmp_bv(OP_ULT, args),
            "bvule" => self.lower_cmp_bv(OP_ULEQ, args),
            "bvugt" => self.lower_cmp_bv(OP_UGT, args),
            "bvuge" => self.lower_cmp_bv(OP_UGEQ, args),
            "bvslt" => self.lower_cmp_bv(OP_SLT, args),
            "bvsle" => self.lower_cmp_bv(OP_SLEQ, args),
            "bvsgt" => self.lower_cmp_bv(OP_SGT, args),
            "bvsge" => self.lower_cmp_bv(OP_SGEQ, args),
            "select" | "store" => Err(EvbdLowerErr::Unsupported(format!(
                "array operator '{op}' is outside the certified pure QF_BV fragment"
            ))),
            other => Err(EvbdLowerErr::Unsupported(format!(
                "operator '{other}' is outside the certified pure QF_BV fragment"
            ))),
        }
    }

    fn finish_slab(&mut self) -> Vec<u8> {
        if self.roots.is_empty() {
            let t = self.mk_bool(true);
            self.roots.push(t);
        }
        self.builder.finish(&self.roots)
    }
}

fn remaining_timeout_ms(deadline: Option<Instant>) -> Option<u64> {
    match deadline {
        None => Some(0),
        Some(dl) => {
            let left = dl.saturating_duration_since(Instant::now());
            if left.is_zero() {
                None
            } else {
                Some(left.as_millis().max(1) as u64)
            }
        }
    }
}

pub(super) fn certify_evbd_slab(
    slab: Vec<u8>,
    timeout_ms: u64,
    max_threads: usize,
    cert_max_bytes: usize,
) -> Result<ObligationCert, String> {
    let evbd_sha256_hex = bytes_to_hex(&sha256_bytes(&slab));
    let res = solve_evbd_certified(
        &slab,
        timeout_ms,
        false,
        true,
        false,
        max_threads.max(1),
        CutPlanOptions::default(),
        cert_max_bytes,
    )?;
    match res.solve.status {
        SolveStatus::Unsat => Ok(ObligationCert {
            evbd_slab: slab,
            evbd_sha256_hex,
            outcome: res.cert,
        }),
        SolveStatus::Unknown => Ok(ObligationCert {
            evbd_slab: slab,
            evbd_sha256_hex,
            outcome: match res.cert {
                CertOutcome::BudgetExceeded(r) => CertOutcome::BudgetExceeded(r),
                CertOutcome::Unsupported(r) => CertOutcome::Unsupported(r),
                _ => CertOutcome::Timeout,
            },
        }),
        SolveStatus::Sat => Err(
            "internal certification error: proved UNSAT discovery obligation evaluated SAT under canonical EVBD"
                .to_string(),
        ),
    }
}

/// Independently lower a synthesis claim from its SMT terms. Discovery
/// literals, assumption selectors and interpolation labels never enter EVBD.
pub(crate) fn certify_refutation(
    base: &str,
    formula: &str,
    timeout_ms: u64,
    max_bytes: usize,
) -> Result<ObligationCert, String> {
    let mut low = Smt2EvbdLowerer::new();
    let cmds = parse_commands(base)?;
    let terms = parse_commands(formula)?;
    match low.exec_commands(&cmds).and_then(|_| low.lower_constraint_list(&terms)) {
        Ok(ids) => low.roots.extend(ids),
        Err(EvbdLowerErr::Unsupported(r)) => return Ok(ObligationCert::unsupported(r)),
        Err(EvbdLowerErr::Parse(e)) => return Err(e),
    }
    certify_evbd_slab(low.finish_slab(), timeout_ms, 1, max_bytes)
}

/// Build and certify the `abduce_guard` safety obligation `UNSAT(base && guard && bad)`
/// as a standard `EVBD` v1 slab + `EVIS-CERT-v1` binary LRAT proof.
pub fn certify_abduce_guard(
    base_smt2: &str,
    bad_cond: &str,
    guard_smt2: &str,
    timeout_ms: u64,
    cert_max_bytes: usize,
) -> Result<ObligationCert, String> {
    let mut low = Smt2EvbdLowerer::new();
    let base_cmds = parse_commands(base_smt2)?;
    if let Err(err) = low.exec_commands(&base_cmds) {
        return match err {
            EvbdLowerErr::Unsupported(r) => Ok(ObligationCert::unsupported(r)),
            EvbdLowerErr::Parse(e) => Err(e),
        };
    }

    let guard_cmds = parse_commands(guard_smt2)?;
    match low.lower_constraint_list(&guard_cmds) {
        Ok(ids) => low.roots.extend(ids),
        Err(EvbdLowerErr::Unsupported(r)) => return Ok(ObligationCert::unsupported(r)),
        Err(EvbdLowerErr::Parse(e)) => return Err(e),
    }

    let bad_nodes = parse_commands(bad_cond)?;
    let mut bad_body = Vec::new();
    for node in bad_nodes {
        if let Some(items) = node.as_list()
            && matches!(
                items.first().and_then(Sexp::sym),
                Some("declare-const" | "declare-fun" | "define-fun")
            )
        {
            if let Err(err) = low.exec_decl_or_def(&node) {
                return match err {
                    EvbdLowerErr::Unsupported(r) => Ok(ObligationCert::unsupported(r)),
                    EvbdLowerErr::Parse(e) => Err(e),
                };
            }
        } else {
            bad_body.push(node);
        }
    }
    match low.lower_constraint_list(&bad_body) {
        Ok(ids) => low.roots.extend(ids),
        Err(EvbdLowerErr::Unsupported(r)) => return Ok(ObligationCert::unsupported(r)),
        Err(EvbdLowerErr::Parse(e)) => return Err(e),
    }

    let slab = low.finish_slab();
    certify_evbd_slab(slab, timeout_ms, 1, cert_max_bytes)
}

/// Build and certify all 3 inductive obligations of `abduce_invariant`:
/// - `init`:      `UNSAT(base && init && !I)`
/// - `inductive`: `UNSAT(base && I(s) && !exit(s) && step(s, s') && !I(s'))`
/// - `safety`:    `UNSAT(base && I(s) && bad(s))`
///
/// Total emitted certificate bytes across all 3 proofs are strictly capped by `cert_max_bytes`.
pub fn certify_abduce_invariant(
    req: &AbduceInvariantRequest,
    predicates: &[String],
    timeout_ms: u64,
    cert_max_bytes: usize,
) -> Result<InvariantCertBundle, String> {
    let deadline = if timeout_ms > 0 {
        Some(Instant::now() + Duration::from_millis(timeout_ms))
    } else {
        None
    };

    let base_expanded = req.expanded_base_smt2()?;
    let base_cmds = parse_commands(&base_expanded)?;
    let init_cmds = parse_commands(&req.init_smt2)?;
    let step_cmds = parse_commands(&req.step_smt2)?;
    let exit_cmds = if req.exit_smt2.trim().is_empty() {
        Vec::new()
    } else {
        parse_commands(&req.exit_smt2)?
    };
    let bad_cmds = parse_commands(&req.bad_smt2)?;

    let mut pred_nodes: Vec<OwnedSexp> = Vec::with_capacity(predicates.len());
    for p in predicates {
        let parsed = parse_commands(p)?;
        if parsed.len() != 1 {
            return Err("expected one Boolean term per invariant predicate".to_string());
        }
        let expr = match parsed[0].as_list() {
            Some([head, body]) if head.sym() == Some("assert") => body,
            _ => &parsed[0],
        };
        pred_nodes.push(OwnedSexp::from_sexp(expr));
    }

    let lower_preds = |low: &mut Smt2EvbdLowerer| -> Result<Vec<u32>, EvbdLowerErr> {
        let mut ids = Vec::with_capacity(pred_nodes.len());
        for pn in &pred_nodes {
            let s = pn.to_sexp();
            ids.push(low.lower_term(&s)?.as_bool()?);
        }
        Ok(ids)
    };

    // Lower `base_cmds` ONCE and clone into all 3 obligations (zero redundant base lowering!).
    let mut base_low = Smt2EvbdLowerer::new();
    match base_low.exec_commands(&base_cmds) {
        Ok(()) => {}
        Err(EvbdLowerErr::Unsupported(r)) => {
            return Ok(InvariantCertBundle {
                init: ObligationCert::unsupported(r.clone()),
                inductive: ObligationCert::unsupported(r.clone()),
                safety: ObligationCert::unsupported(r),
            });
        }
        Err(EvbdLowerErr::Parse(e)) => return Err(e),
    }

    let mut remaining_bytes = cert_max_bytes;

    // 1. Initiation: UNSAT(base && init && !I)
    let init_cert = {
        let mut low = base_low.clone();
        let build_res: Result<Vec<u8>, EvbdLowerErr> = (|| {
            let init_ids = low.lower_constraint_list(&init_cmds)?;
            low.roots.extend(init_ids);
            let i_ids = lower_preds(&mut low)?;
            let i_node = low.mk_and_list(&i_ids);
            let not_i = low.mk_not(i_node);
            low.roots.push(not_i);
            Ok(low.finish_slab())
        })();
        match build_res {
            Err(EvbdLowerErr::Unsupported(r)) => ObligationCert::unsupported(r),
            Err(EvbdLowerErr::Parse(e)) => return Err(e),
            Ok(slab) => match remaining_timeout_ms(deadline) {
                None => ObligationCert::timeout(),
                Some(rem) => {
                    let ob = certify_evbd_slab(slab, rem, 1, remaining_bytes)?;
                    if let CertOutcome::Certified(ref art) = ob.outcome {
                        remaining_bytes = remaining_bytes.saturating_sub(art.bytes.len());
                    }
                    ob
                }
            },
        }
    };

    // 2. Inductive preservation: UNSAT(base && I(s) && !exit(s) && step(s, s') && !I(s'))
    let inductive_cert = {
        let mut low = base_low.clone();
        let build_res: Result<Vec<u8>, EvbdLowerErr> = (|| {
            let i_now_ids = lower_preds(&mut low)?;
            low.roots.extend(i_now_ids);
            if !exit_cmds.is_empty() {
                let exit_ids = low.lower_constraint_list(&exit_cmds)?;
                let exit_node = low.mk_and_list(&exit_ids);
                let not_exit = low.mk_not(exit_node);
                low.roots.push(not_exit);
            }
            let step_ids = low.lower_constraint_list(&step_cmds)?;
            low.roots.extend(step_ids);

            // Capture-avoiding simultaneous substitution of phi current -> next variables!
            let mut rename = HashMap::with_capacity(req.phi_vars.len());
            for v in &req.phi_vars {
                let next_val = low.lookup(&v.next_name).ok_or_else(|| {
                    EvbdLowerErr::Parse(format!("missing next-state variable '{}'", v.next_name))
                })?;
                rename.insert(v.name.clone(), next_val);
            }
            low.scopes.push(rename);
            let i_next_res = lower_preds(&mut low);
            low.scopes.pop();
            let i_next_ids = i_next_res?;
            let i_next = low.mk_and_list(&i_next_ids);
            let not_i_next = low.mk_not(i_next);
            low.roots.push(not_i_next);
            Ok(low.finish_slab())
        })();
        match build_res {
            Err(EvbdLowerErr::Unsupported(r)) => ObligationCert::unsupported(r),
            Err(EvbdLowerErr::Parse(e)) => return Err(e),
            Ok(slab) => match remaining_timeout_ms(deadline) {
                None => ObligationCert::timeout(),
                Some(rem) => {
                    let ob = certify_evbd_slab(slab, rem, 1, remaining_bytes)?;
                    if let CertOutcome::Certified(ref art) = ob.outcome {
                        remaining_bytes = remaining_bytes.saturating_sub(art.bytes.len());
                    }
                    ob
                }
            },
        }
    };

    // 3. Safety: UNSAT(base && I(s) && bad(s))
    let safety_cert = {
        let mut low = base_low;
        let build_res: Result<Vec<u8>, EvbdLowerErr> = (|| {
            let i_now_ids = lower_preds(&mut low)?;
            low.roots.extend(i_now_ids);
            let bad_ids = low.lower_constraint_list(&bad_cmds)?;
            low.roots.extend(bad_ids);
            Ok(low.finish_slab())
        })();
        match build_res {
            Err(EvbdLowerErr::Unsupported(r)) => ObligationCert::unsupported(r),
            Err(EvbdLowerErr::Parse(e)) => return Err(e),
            Ok(slab) => match remaining_timeout_ms(deadline) {
                None => ObligationCert::timeout(),
                Some(rem) => certify_evbd_slab(slab, rem, 1, remaining_bytes)?,
            },
        }
    };

    Ok(InvariantCertBundle {
        init: init_cert,
        inductive: inductive_cert,
        safety: safety_cert,
    })
}

/// Build the exact `EVBD` v1 verification slab for a `cegis_synth` candidate directly from
/// already-parsed `Sexp` slices (zero re-parsing when called inside the CEGIS verifier!).
pub(super) fn build_cegis_evbd_parsed(
    req: &CegisSynthRequest,
    params: &BTreeMap<String, ModelVal>,
    helper_cmds: &[Sexp<'_>],
    param_constr_cmds: &[Sexp<'_>],
    precond_cmds: &[Sexp<'_>],
    spec_defs: &[&Sexp<'_>],
    spec_expr: &Sexp<'_>,
    sketch_defs: &[&Sexp<'_>],
    sketch_expr_opt: Option<&Sexp<'_>>,
) -> Result<Result<Vec<u8>, String>, String> {
    let mut low = Smt2EvbdLowerer::new();
    let build_res: Result<Vec<u8>, EvbdLowerErr> = (|| {
        low.exec_commands(helper_cmds)?;

        // Bind concrete synthesized parameters as exact EVBD constants!
        for p in &req.params {
            let mv = params.get(&p.name).cloned().unwrap_or_else(|| {
                if p.width == 0 {
                    ModelVal::Bool(false)
                } else {
                    ModelVal::BvHex(bits_to_hex_string(&vec![false; p.width]))
                }
            });
            let cval = low.mk_model_val(&mv, p.width)?;
            low.globals.insert(p.name.clone(), cval);
        }

        // Optional `param_constraints_smt2` evaluated on the concrete synthesized params.
        let param_constr_ok = if param_constr_cmds.is_empty() {
            None
        } else {
            let ids = low.lower_constraint_list(param_constr_cmds)?;
            Some(low.mk_and_list(&ids))
        };

        // Declare universally quantified inputs as free EVBD symbols.
        for inp in &req.inputs {
            let sort = if inp.width == 0 {
                EvbdSort::Bool
            } else {
                if inp.width > u16::MAX as usize {
                    return Err(EvbdLowerErr::Unsupported(format!(
                        "input '{}' width {} exceeds EVBD u16 maximum (65535)",
                        inp.name, inp.width
                    )));
                }
                EvbdSort::Bv(inp.width as u16)
            };
            low.declare_var(&inp.name, sort);
        }

        let pre_ids = if precond_cmds.is_empty() {
            Vec::new()
        } else {
            low.lower_constraint_list(precond_cmds)?
        };

        for d in spec_defs {
            low.exec_decl_or_def(d)?;
        }
        for d in sketch_defs {
            low.exec_decl_or_def(d)?;
        }

        let v_spec = low.lower_term(spec_expr)?;
        let v_bad = if let Some(sk_expr) = sketch_expr_opt {
            let v_sk = low.lower_term(sk_expr)?;
            if v_sk.sort != v_spec.sort {
                return Err(EvbdLowerErr::Parse(
                    "cegis_synth sketch and spec sort mismatch".to_string(),
                ));
            }
            low.mk_binary(OP_DISTINCT, EvbdSort::Bool, v_sk.id, v_spec.id)
                .id
        } else {
            let b = v_spec.as_bool()?;
            low.mk_not(b)
        };

        if let Some(pc_ok) = param_constr_ok {
            let neg_pc = low.mk_not(pc_ok);
            let mut bad_conj = pre_ids;
            bad_conj.push(v_bad);
            let spec_fail = low.mk_and_list(&bad_conj);
            let root = low.mk_binary(OP_OR, EvbdSort::Bool, neg_pc, spec_fail).id;
            low.roots.push(root);
        } else {
            low.roots.extend(pre_ids);
            low.roots.push(v_bad);
        }

        Ok(low.finish_slab())
    })();

    match build_res {
        Ok(s) => Ok(Ok(s)),
        Err(EvbdLowerErr::Unsupported(r)) => Ok(Err(r)),
        Err(EvbdLowerErr::Parse(e)) => Err(e),
    }
}

/// Build and certify the final `cegis_synth` universal verification obligation:
/// - Equivalence mode: `UNSAT(precond(inputs) && (sketch(params, inputs) != spec(inputs)))`
/// - Predicate mode:   `UNSAT(precond(inputs) && !spec(params, inputs))`
/// (and when `param_constraints_smt2` is non-empty, `UNSAT(!param_constraints(params) || ...)`).
pub fn certify_cegis_synth(
    req: &CegisSynthRequest,
    params: &BTreeMap<String, ModelVal>,
    timeout_ms: u64,
    cert_max_bytes: usize,
) -> Result<ObligationCert, String> {
    let helper_cmds = if req.helpers_smt2.trim().is_empty() {
        Vec::new()
    } else {
        parse_commands(&req.helpers_smt2)?
    };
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

    let slab = match build_cegis_evbd_parsed(
        req,
        params,
        &helper_cmds,
        &param_constr_cmds,
        &precond_cmds,
        &spec_defs,
        spec_expr,
        &sketch_defs,
        sketch_expr_opt,
    )? {
        Ok(s) => s,
        Err(r) => return Ok(ObligationCert::unsupported(r)),
    };
    certify_evbd_slab(slab, timeout_ms, req.max_threads, cert_max_bytes)
}


/// A cheaper universal sketch would also satisfy every concrete example.
/// Keep parameters symbolic here (the reverse of the universal certificate).
/// Rebuild from source and examples, without using a SAT clause or cost bit
/// from the optimizer. A checked u64 sum bounds every partial sum.
pub(super) fn certify_cost_bound(
    req: &CegisSynthRequest,
    weights: &[(String, u64)],
    cost: u64,
    examples: &[Vec<String>],
    deadline: Option<Instant>,
    budget: usize,
) -> Result<ObligationCert, String> {
    let mut low = Smt2EvbdLowerer::new();
    let build = (|| -> Result<(), EvbdLowerErr> {
        low.exec_commands(&parse_commands(&req.helpers_smt2)?)?;
        for p in &req.params {
            let sort = if p.width == 0 {
                EvbdSort::Bool
            } else {
                EvbdSort::Bv(u16::try_from(p.width).map_err(|_| {
                    EvbdLowerErr::Unsupported("parameter exceeds EVBD width".into())
                })?)
            };
            low.declare_var(&p.name, sort);
        }
        let ids = low.lower_constraint_list(&parse_commands(&req.param_constraints_smt2)?)?;
        low.roots.extend(ids);
        let zero = low.mk_bv_const(&Bv::zero(64))?;
        let mut sum = zero;
        for (term, n) in weights {
            let cond = low.lower_constraint_list(&parse_commands(term)?)?[0];
            let weight = low.mk_bv_const(&Bv::constant(*n, 64))?;
            let penalty = low.mk_nary(OP_ITE, zero.sort, &[cond, weight.id, zero.id]);
            sum = low.mk_binary(OP_BADD, zero.sort, sum.id, penalty.id);
        }
        let bound = low.mk_bv_const(&Bv::constant(cost, 64))?;
        let cheaper = low.mk_binary(OP_ULT, EvbdSort::Bool, sum.id, bound.id);
        low.roots.push(cheaper.id);

        let pre = parse_commands(&req.precond_smt2)?;
        let spec = parse_commands(&req.spec_smt2)?;
        let (spec_defs, target) = split_optional_defs_and_expr(&spec, "spec_smt2")?;
        let sketch = parse_commands(&req.sketch_smt2)?;
        let (sketch_defs, body) = if sketch.is_empty() {
            (Vec::new(), None)
        } else {
            let (defs, body) = split_optional_defs_and_expr(&sketch, "sketch_smt2")?;
            (defs, Some(body))
        };
        for example in examples {
            if remaining_timeout_ms(deadline).is_none() {
                break; // expiration is checked again before solving
            }
            for (input, value) in req.inputs.iter().zip(example) {
                let v = match parse_const_term_val(value, input.width)? {
                    TermVal::Bool(b) => EvbdVal { id: low.mk_bool(b == Signal::TRUE), sort: EvbdSort::Bool },
                    TermVal::Bv(bv) => low.mk_bv_const(&bv)?,
                    TermVal::Array(_) => return Err("expected scalar example".to_string().into()),
                };
                low.globals.insert(input.name.clone(), v);
            }
            let ids = low.lower_constraint_list(&pre)?;
            let guard = low.mk_and_list(&ids);
            for def in spec_defs.iter().chain(&sketch_defs) {
                low.exec_decl_or_def(def)?;
            }
            let spec = low.lower_term(target)?;
            let holds = if let Some(body) = body {
                let actual = low.lower_term(body)?;
                low.mk_binary(OP_EQ, EvbdSort::Bool, spec.id, actual.id).id
            } else {
                spec.as_bool()?
            };
            let ok = low.mk_binary(OP_IMPLIES, EvbdSort::Bool, guard, holds);
            low.roots.push(ok.id);
        }
        Ok(())
    })();
    match build {
        Err(EvbdLowerErr::Unsupported(r)) => return Ok(ObligationCert::unsupported(r)),
        Err(EvbdLowerErr::Parse(e)) => return Err(e),
        Ok(()) => {}
    }
    let Some(ms) = remaining_timeout_ms(deadline) else {
        return Ok(ObligationCert::timeout());
    };
    certify_evbd_slab(low.finish_slab(), ms, req.max_threads, budget)
}
