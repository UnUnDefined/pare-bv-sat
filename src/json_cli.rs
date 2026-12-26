//! Zero-dependency JSON parser, serializer, and NDJSON command dispatcher for `pare-bv-sat`.
//!
//! Directly consumes Pare's canonical JSON AST format:
//!   - `"dst"`, `"src"`, `"k"`, `"acc"`, `"elem"` -> `Expr::Var`
//!   - `0`, `27`, `4294967295`                    -> `Expr::Lit`
//!   - `["add", a, b]`                            -> `Expr::Bin(Op::Add, a, b)`
//!   - `["extract", hi, lo, e]`                   -> `Expr::Extract`
//!   - `["concat", hi, lo]`                       -> `Expr::Concat`
//!   - `["zext", extra, e]` / `["sext", extra, e]` -> `Expr::ZeroExt` / `Expr::SignExt`
//!
//! Supports both one-shot (`--json`) and persistent line-delimited (`--serve`) modes.

mod proof_synth;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::{BufRead, Write};
use std::time::Instant;

use crate::bv::{BvResult, prove_equiv};
use crate::consensus::{
    BitwuzlaWorker, ConsensusVerdict, Route, certify_equiv_consensus, classify_query,
    search_equiv_routed,
};
use crate::fold_search::{Absorber, discover_fold, steady_input};
use crate::ir::{Expr, Guard, Op};
use crate::smt2::{export_equiv_smt2, sha256_hex};
use crate::superopt::superoptimize;

// ---------------------------------------------------------------------------
// Minimal RFC 8259 JSON Value + Parser (zero external crates)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Int(i128),
    Float(f64),
    Str(String),
    Array(Vec<Json>),
    Object(BTreeMap<String, Json>),
}

impl Json {
    pub fn as_obj(&self) -> Result<&BTreeMap<String, Json>, String> {
        match self {
            Json::Object(m) => Ok(m),
            _ => Err("expected JSON object".to_string()),
        }
    }

    pub fn as_str(&self) -> Result<&str, String> {
        match self {
            Json::Str(s) => Ok(s),
            _ => Err("expected JSON string".to_string()),
        }
    }

    pub fn as_u64(&self) -> Result<u64, String> {
        match self {
            Json::Int(n) if *n >= 0 && *n <= u64::MAX as i128 => Ok(*n as u64),
            _ => Err("expected nonnegative u64 integer".to_string()),
        }
    }

    pub fn as_bool(&self) -> Result<bool, String> {
        match self {
            Json::Bool(b) => Ok(*b),
            _ => Err("expected JSON boolean".to_string()),
        }
    }

    pub fn as_array(&self) -> Result<&[Json], String> {
        match self {
            Json::Array(a) => Ok(a),
            _ => Err("expected JSON array".to_string()),
        }
    }

    pub fn to_json_string(&self) -> String {
        let mut out = String::new();
        self.write_to(&mut out);
        out
    }

    fn write_to(&self, out: &mut String) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Int(n) => {
                let _ = write!(out, "{n}");
            }
            Json::Float(f) => {
                if f.is_finite() {
                    let _ = write!(out, "{f:.3}");
                } else {
                    out.push_str("null");
                }
            }
            Json::Str(s) => write_json_str(s, out),
            Json::Array(arr) => {
                out.push('[');
                for (i, v) in arr.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    v.write_to(out);
                }
                out.push(']');
            }
            Json::Object(map) => {
                out.push('{');
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_json_str(k, out);
                    out.push(':');
                    v.write_to(out);
                }
                out.push('}');
            }
        }
    }
}

fn write_json_str(s: &str, out: &mut String) {
    out.push('"');
    // Long base64 blobs can be copied in bulk. A full byte scan can
    // vectorize, and all characters that need escaping are single-byte.
    if s.len() >= 256 && !s.bytes().fold(false, |escape, b| {
        escape | matches!(b, 0..=31 | b'"' | b'\\')
    }) {
        out.push_str(s);
        out.push('"');
        return;
    }
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self) -> Result<Json, String> {
        match self.peek() {
            Some(b'n') => self.parse_literal(b"null", Json::Null),
            Some(b't') => self.parse_literal(b"true", Json::Bool(true)),
            Some(b'f') => self.parse_literal(b"false", Json::Bool(false)),
            Some(b'"') => self.parse_string().map(Json::Str),
            Some(b'[') => self.parse_array(),
            Some(b'{') => self.parse_object(),
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            Some(c) => Err(format!("unexpected byte '{}' at offset {}", c as char, self.pos)),
            None => Err("unexpected end of JSON input".to_string()),
        }
    }

    fn parse_literal(&mut self, lit: &[u8], val: Json) -> Result<Json, String> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid JSON literal at offset {}", self.pos))
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.pos += 1; // skip opening '"'
        let mut s = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            match b {
                b'"' => return Ok(s),
                b'\\' => {
                    if self.pos >= self.bytes.len() {
                        return Err("unterminated escape sequence".to_string());
                    }
                    let esc = self.bytes[self.pos];
                    self.pos += 1;
                    match esc {
                        b'"' => s.push('"'),
                        b'\\' => s.push('\\'),
                        b'/' => s.push('/'),
                        b'n' => s.push('\n'),
                        b'r' => s.push('\r'),
                        b't' => s.push('\t'),
                        b'b' => s.push('\u{0008}'),
                        b'f' => s.push('\u{000c}'),
                        b'u' => {
                            if self.pos + 4 > self.bytes.len() {
                                return Err("truncated \\uXXXX escape".to_string());
                            }
                            let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                                .map_err(|_| "invalid utf8 in \\u escape")?;
                            let code = u32::from_str_radix(hex, 16)
                                .map_err(|_| format!("invalid hex in \\u{hex}"))?;
                            self.pos += 4;
                            let ch = char::from_u32(code)
                                .ok_or_else(|| format!("invalid unicode scalar {code:#x}"))?;
                            s.push(ch);
                        }
                        _ => return Err(format!("unknown escape \\{}", esc as char)),
                    }
                }
                _ => {
                    // Preserve full UTF-8 multibyte chars cleanly.
                    let start = self.pos - 1;
                    let mut end = self.pos;
                    while end < self.bytes.len() && (self.bytes[end] & 0xC0) == 0x80 {
                        end += 1;
                    }
                    let slice = std::str::from_utf8(&self.bytes[start..end])
                        .map_err(|_| "invalid UTF-8 in string")?;
                    s.push_str(slice);
                    self.pos = end;
                }
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_number(&mut self) -> Result<Json, String> {
        let start = self.pos;
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        let mut is_float = false;
        if self.bytes.get(self.pos) == Some(&b'.') {
            is_float = true;
            self.pos += 1;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
        }
        if matches!(self.bytes.get(self.pos), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.bytes.get(self.pos), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
        }
        let slice = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "invalid number utf8")?;
        if is_float {
            slice
                .parse::<f64>()
                .map(Json::Float)
                .map_err(|e| format!("invalid float '{slice}': {e}"))
        } else {
            slice
                .parse::<i128>()
                .map(Json::Int)
                .map_err(|e| format!("invalid integer '{slice}': {e}"))
        }
    }

    fn parse_array(&mut self) -> Result<Json, String> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(Json::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    return Ok(Json::Array(items));
                }
                _ => return Err(format!("expected ',' or ']' at offset {}", self.pos)),
            }
        }
    }

    fn parse_object(&mut self) -> Result<Json, String> {
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(Json::Object(map));
        }
        loop {
            if self.peek() != Some(b'"') {
                return Err(format!("expected string key at offset {}", self.pos));
            }
            let key = self.parse_string()?;
            if self.peek() != Some(b':') {
                return Err(format!("expected ':' after key '{key}' at offset {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_value()?;
            map.insert(key, val);
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(Json::Object(map));
                }
                _ => return Err(format!("expected ',' or '}}' at offset {}", self.pos)),
            }
        }
    }
}

pub fn parse_json(input: &str) -> Result<Json, String> {
    let mut p = Parser::new(input);
    let v = p.parse_value()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("trailing characters at offset {}", p.pos));
    }
    Ok(v)
}

// ---------------------------------------------------------------------------
// Pare AST <-> JSON Conversion
// ---------------------------------------------------------------------------

pub fn json_to_expr(v: &Json) -> Result<Expr, String> {
    match v {
        Json::Str(s) => {
            if s.is_empty() || s.contains('\0') {
                return Err("variable name must be non-empty without NUL".to_string());
            }
            Ok(Expr::Var(s.clone()))
        }
        Json::Int(n) => {
            if *n < 0 || *n > u64::MAX as i128 {
                return Err(format!("literal out of u64 range: {n}"));
            }
            Ok(Expr::Lit(*n as u64))
        }
        Json::Array(items) => {
            if items.is_empty() {
                return Err("empty expression array".to_string());
            }
            let op_name = items[0].as_str()?;
            match op_name {
                "extract" => {
                    if items.len() != 4 {
                        return Err("extract expects [\"extract\", hi, lo, expr]".to_string());
                    }
                    let hi = items[1].as_u64()? as u16;
                    let lo = items[2].as_u64()? as u16;
                    if hi < lo {
                        return Err(format!("extract requires hi >= lo, got {hi} < {lo}"));
                    }
                    Ok(Expr::extract(hi, lo, json_to_expr(&items[3])?))
                }
                "concat" => {
                    if items.len() != 3 {
                        return Err("concat expects [\"concat\", hi, lo]".to_string());
                    }
                    Ok(Expr::concat(json_to_expr(&items[1])?, json_to_expr(&items[2])?))
                }
                "zext" | "zero_extend" => {
                    if items.len() != 3 {
                        return Err("zext expects [\"zext\", extra_bits, expr]".to_string());
                    }
                    let extra = items[1].as_u64()? as u16;
                    Ok(Expr::zero_ext(extra, json_to_expr(&items[2])?))
                }
                "sext" | "sign_extend" => {
                    if items.len() != 3 {
                        return Err("sext expects [\"sext\", extra_bits, expr]".to_string());
                    }
                    let extra = items[1].as_u64()? as u16;
                    Ok(Expr::sign_ext(extra, json_to_expr(&items[2])?))
                }
                other => {
                    if items.len() != 3 {
                        return Err(format!("binary op '{other}' expects 2 operands"));
                    }
                    let op = Op::from_name(other)
                        .ok_or_else(|| format!("unsupported operator '{other}'"))?;
                    Ok(Expr::bin(op, json_to_expr(&items[1])?, json_to_expr(&items[2])?))
                }
            }
        }
        _ => Err("expected variable string, integer literal, or [op, ...] array".to_string()),
    }
}

pub fn expr_to_json(e: &Expr) -> Json {
    match e {
        Expr::Var(s) => Json::Str(s.clone()),
        Expr::Lit(n) => Json::Int(*n as i128),
        Expr::Bin(op, a, b) => Json::Array(vec![
            Json::Str(op.name().to_string()),
            expr_to_json(a),
            expr_to_json(b),
        ]),
        Expr::Extract { hi, lo, expr } => Json::Array(vec![
            Json::Str("extract".to_string()),
            Json::Int(*hi as i128),
            Json::Int(*lo as i128),
            expr_to_json(expr),
        ]),
        Expr::Concat(hi, lo) => Json::Array(vec![
            Json::Str("concat".to_string()),
            expr_to_json(hi),
            expr_to_json(lo),
        ]),
        Expr::ZeroExt { extra, expr } => Json::Array(vec![
            Json::Str("zext".to_string()),
            Json::Int(*extra as i128),
            expr_to_json(expr),
        ]),
        Expr::SignExt { extra, expr } => Json::Array(vec![
            Json::Str("sext".to_string()),
            Json::Int(*extra as i128),
            expr_to_json(expr),
        ]),
    }
}

pub fn json_to_guard(v: Option<&Json>) -> Result<Guard, String> {
    let Some(v) = v else {
        return Ok(Guard::Always);
    };
    if matches!(v, Json::Null) {
        return Ok(Guard::Always);
    }
    let obj = v.as_obj()?;
    let kind = obj
        .get("kind")
        .ok_or("guard missing 'kind'")?
        .as_str()?;
    match kind {
        "always" => Ok(Guard::Always),
        "eq" => Ok(Guard::Eq(obj.get("value").ok_or("eq guard missing 'value'")?.as_u64()?)),
        "ge" => Ok(Guard::Ge(obj.get("value").ok_or("ge guard missing 'value'")?.as_u64()?)),
        "le" => Ok(Guard::Le(obj.get("value").ok_or("le guard missing 'value'")?.as_u64()?)),
        "range" => Ok(Guard::Range(
            obj.get("lo").ok_or("range guard missing 'lo'")?.as_u64()?,
            obj.get("hi").ok_or("range guard missing 'hi'")?.as_u64()?,
        )),
        "pow2" => Ok(Guard::Pow2),
        other => Err(format!("unsupported guard kind '{other}'")),
    }
}

pub fn guard_to_json(g: &Guard) -> Json {
    let mut m = BTreeMap::new();
    match *g {
        Guard::Always => {
            m.insert("kind".to_string(), Json::Str("always".to_string()));
        }
        Guard::Eq(v) => {
            m.insert("kind".to_string(), Json::Str("eq".to_string()));
            m.insert("value".to_string(), Json::Int(v as i128));
        }
        Guard::Ge(v) => {
            m.insert("kind".to_string(), Json::Str("ge".to_string()));
            m.insert("value".to_string(), Json::Int(v as i128));
        }
        Guard::Le(v) => {
            m.insert("kind".to_string(), Json::Str("le".to_string()));
            m.insert("value".to_string(), Json::Int(v as i128));
        }
        Guard::Range(lo, hi) => {
            m.insert("kind".to_string(), Json::Str("range".to_string()));
            m.insert("lo".to_string(), Json::Int(lo as i128));
            m.insert("hi".to_string(), Json::Int(hi as i128));
        }
        Guard::Pow2 => {
            m.insert("kind".to_string(), Json::Str("pow2".to_string()));
        }
    }
    Json::Object(m)
}

fn route_str(r: Route) -> &'static str {
    match r {
        Route::PareFirst => "pare_first",
        Route::BitwuzlaFirst => "bitwuzla_first",
    }
}

fn model_to_json(m: &BTreeMap<String, u64>) -> Json {
    let mut out = BTreeMap::new();
    for (k, &v) in m {
        out.insert(k.clone(), Json::Int(v as i128));
    }
    Json::Object(out)
}

// ---------------------------------------------------------------------------
// JSON Command Dispatcher
// ---------------------------------------------------------------------------

use std::sync::atomic::{AtomicUsize, Ordering};

static DEFAULT_MAX_THREADS: AtomicUsize = AtomicUsize::new(0);

/// Set the process-wide default COI thread cap (`0` = auto up to 8, `1` = sequential).
pub fn set_default_threads(threads: usize) {
    DEFAULT_MAX_THREADS.store(threads, Ordering::Relaxed);
}

/// Get the process-wide default COI thread cap.
pub fn default_threads() -> usize {
    DEFAULT_MAX_THREADS.load(Ordering::Relaxed)
}

pub(crate) fn format_solve_result_json(
    res: crate::smt2_parser::Smt2SolveResult,
    produce_model: bool,
    emit_cuts: bool,
    req_id: Option<u64>,
) -> Json {
    let status_str = status_to_str(res.status);
    let mut m = BTreeMap::new();
    m.insert("ok".to_string(), Json::Bool(true));
    if let Some(id) = req_id {
        m.insert("req_id".to_string(), Json::Int(id as i128));
    }
    m.insert("status".to_string(), Json::Str(status_str.to_string()));
    m.insert(
        "elapsed_ms".to_string(),
        Json::Float(res.elapsed_us as f64 / 1000.0),
    );
    m.insert("aig_nodes".to_string(), Json::Int(res.aig_nodes as i128));
    m.insert(
        "dead_defs_sliced".to_string(),
        Json::Int(res.dead_defs_sliced as i128),
    );
    m.insert(
        "fraig_merges".to_string(),
        Json::Int(res.fraig_merges as i128),
    );
    m.insert(
        "fraig_const_merges".to_string(),
        Json::Int(res.fraig_const_merges as i128),
    );
    m.insert(
        "fraig_sat_checks".to_string(),
        Json::Int(res.fraig_sat_checks as i128),
    );
    if let Some(reason) = res.reason {
        m.insert("reason".to_string(), Json::Str(reason));
    }
    if emit_cuts {
        let cuts_json: Vec<Json> = res
            .cuts
            .into_iter()
            .map(|c| {
                let mut cm = BTreeMap::new();
                cm.insert("lhs".to_string(), Json::Str(c.lhs));
                cm.insert("rhs".to_string(), Json::Str(c.rhs));
                cm.insert("width".to_string(), Json::Int(c.width as i128));
                cm.insert(
                    "structural_match".to_string(),
                    Json::Bool(c.structural_match),
                );
                Json::Object(cm)
            })
            .collect();
        m.insert("cuts".to_string(), Json::Array(cuts_json));
        let plan_json: Vec<Json> = res.cut_plan.into_iter().map(Json::Str).collect();
        m.insert("cut_plan".to_string(), Json::Array(plan_json));
        m.insert("cut_plan_capped".to_string(), Json::Bool(res.cut_plan_capped));
    }
    if produce_model && res.status == crate::sat::SolveStatus::Sat {
        let mut model_map = BTreeMap::new();
        for (k, v) in res.model {
            match v {
                crate::smt2_parser::ModelVal::Bool(b) => {
                    model_map.insert(k, Json::Bool(b));
                }
                crate::smt2_parser::ModelVal::BvHex(hex) => {
                    model_map.insert(k, Json::Str(hex));
                }
            }
        }
        m.insert("model".to_string(), Json::Object(model_map));
    }
    Json::Object(m)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CertFraming {
    Base64,
    Binary,
    Memfd,
}

pub(crate) struct BinaryBlob {
    pub role: &'static str,
    pub bytes: Vec<u8>,
}

pub(crate) struct FramedReply {
    pub json: String,
    pub framing: CertFraming,
    pub blobs: Vec<BinaryBlob>,
    pub req_id: Option<u64>,
}

fn parse_cert_framing(
    obj: &BTreeMap<String, Json>,
    allow_binary: bool,
    allow_memfd: bool,
) -> Result<CertFraming, String> {
    let Some(v) = obj.get("cert_framing") else {
        return Ok(CertFraming::Base64);
    };
    match v.as_str()? {
        "base64" => Ok(CertFraming::Base64),
        "binary" => {
            if !allow_binary {
                return Err("cert_framing='binary' requires --serve-bin".to_string());
            }
            Ok(CertFraming::Binary)
        }
        "memfd" => {
            if !allow_memfd {
                return Err(
                    "cert_framing='memfd' requires --serve-bin --sock-fd <fd> on Linux".to_string(),
                );
            }
            Ok(CertFraming::Memfd)
        }
        other => Err(format!(
            "invalid cert_framing '{other}' (expected 'base64', 'binary', or 'memfd')"
        )),
    }
}

pub(crate) fn attach_binary_blobs_metadata(
    m: &mut BTreeMap<String, Json>,
    framing: CertFraming,
    blobs: &[BinaryBlob],
) {
    if framing == CertFraming::Base64 {
        return;
    }
    let framing_str = match framing {
        CertFraming::Binary => "binary",
        CertFraming::Memfd => "memfd",
        CertFraming::Base64 => unreachable!(),
    };
    m.insert("cert_framing".to_string(), Json::Str(framing_str.to_string()));
    if framing == CertFraming::Memfd {
        let total_bytes: usize = blobs.iter().map(|b| b.bytes.len()).sum();
        m.insert("memfd_sent".to_string(), Json::Bool(total_bytes > 0));
    }
    let mut off: usize = 0;
    let mut entries = Vec::with_capacity(blobs.len());
    for (idx, b) in blobs.iter().enumerate() {
        let mut bm = BTreeMap::new();
        bm.insert("role".to_string(), Json::Str(b.role.to_string()));
        bm.insert("index".to_string(), Json::Int(idx as i128));
        bm.insert("offset".to_string(), Json::Int(off as i128));
        bm.insert("bytes".to_string(), Json::Int(b.bytes.len() as i128));
        off += b.bytes.len();
        entries.push(Json::Object(bm));
    }
    m.insert("binary_blobs".to_string(), Json::Array(entries));
}

pub(crate) fn format_certified_solve_result_with_blobs(
    res: crate::bv_cert::CertifiedEvbdResult,
    produce_model: bool,
    emit_cuts: bool,
    req_id: Option<u64>,
    framing: CertFraming,
) -> (Json, Vec<BinaryBlob>) {
    let mut json = format_solve_result_json(res.solve, produce_model, emit_cuts, req_id);
    let mut blobs = Vec::new();
    if let Json::Object(ref mut m) = json {
        match res.cert {
            crate::bv_cert::CertOutcome::Certified(art) => {
                m.insert("cert_status".to_string(), Json::Str("certified".to_string()));
                m.insert(
                    "cert_format".to_string(),
                    Json::Str("EVIS-CERT-v1".to_string()),
                );
                m.insert(
                    "cert_bytes".to_string(),
                    Json::Int(art.bytes.len() as i128),
                );
                m.insert("cert_sha256".to_string(), Json::Str(art.sha256_hex));
                m.insert(
                    "cert_num_vars".to_string(),
                    Json::Int(art.num_vars as i128),
                );
                m.insert(
                    "cert_num_orig_clauses".to_string(),
                    Json::Int(art.num_orig_clauses as i128),
                );
                m.insert(
                    "cert_num_steps".to_string(),
                    Json::Int(art.num_steps as i128),
                );
                if framing == CertFraming::Base64 {
                    m.insert(
                        "cert_b64".to_string(),
                        Json::Str(crate::bindag::encode_base64(&art.bytes)),
                    );
                } else {
                    let idx = blobs.len();
                    blobs.push(BinaryBlob {
                        role: "cert",
                        bytes: art.bytes,
                    });
                    m.insert("cert_blob_index".to_string(), Json::Int(idx as i128));
                }
            }
            crate::bv_cert::CertOutcome::Unsupported(reason) => {
                m.insert(
                    "cert_status".to_string(),
                    Json::Str("unsupported".to_string()),
                );
                m.insert("cert_reason".to_string(), Json::Str(reason));
            }
            crate::bv_cert::CertOutcome::BudgetExceeded(reason) => {
                m.insert(
                    "cert_status".to_string(),
                    Json::Str("budget_exceeded".to_string()),
                );
                m.insert("cert_reason".to_string(), Json::Str(reason));
            }
            crate::bv_cert::CertOutcome::NotApplicable => {
                m.insert(
                    "cert_status".to_string(),
                    Json::Str("not_applicable".to_string()),
                );
            }
            crate::bv_cert::CertOutcome::Timeout => {
                m.insert("cert_status".to_string(), Json::Str("timeout".to_string()));
            }
        }
        attach_binary_blobs_metadata(m, framing, &blobs);
    }
    (json, blobs)
}

fn parse_emit_cert_opts(obj: &BTreeMap<String, Json>) -> Result<(bool, usize), String> {
    let emit_cert = obj
        .get("emit_cert")
        .map(|v| v.as_bool())
        .transpose()?
        .unwrap_or(false);
    let max_cert_bytes = obj
        .get("max_cert_bytes")
        .or_else(|| obj.get("cert_max_bytes"))
        .map(|v| v.as_u64())
        .transpose()?
        .map(|n| {
            if n == 0 {
                crate::lrat::DEFAULT_CERT_MAX_BYTES
            } else {
                n as usize
            }
        })
        .unwrap_or(crate::lrat::DEFAULT_CERT_MAX_BYTES);
    Ok((emit_cert, max_cert_bytes))
}

fn remaining_ms_from_start(t_start: std::time::Instant, timeout_ms: u64) -> Option<u64> {
    if timeout_ms == 0 {
        return Some(0);
    }
    let elapsed_ms = t_start.elapsed().as_millis() as u64;
    if elapsed_ms >= timeout_ms {
        None
    } else {
        Some((timeout_ms - elapsed_ms).max(1))
    }
}

fn insert_obligation_cert_fields_with_blobs(
    m: &mut BTreeMap<String, Json>,
    ob: crate::smt2_parser::ObligationCert,
    cert_role: &'static str,
    evbd_role: &'static str,
    blobs: Option<&mut Vec<BinaryBlob>>,
) {
    match ob.outcome {
        crate::bv_cert::CertOutcome::Certified(art) => {
            m.insert("cert_status".to_string(), Json::Str("certified".to_string()));
            m.insert(
                "cert_format".to_string(),
                Json::Str("EVIS-CERT-v1".to_string()),
            );
            m.insert(
                "cert_bytes".to_string(),
                Json::Int(art.bytes.len() as i128),
            );
            m.insert("cert_sha256".to_string(), Json::Str(art.sha256_hex));
            m.insert(
                "cert_num_vars".to_string(),
                Json::Int(art.num_vars as i128),
            );
            m.insert(
                "cert_num_orig_clauses".to_string(),
                Json::Int(art.num_orig_clauses as i128),
            );
            m.insert(
                "cert_num_steps".to_string(),
                Json::Int(art.num_steps as i128),
            );
            m.insert(
                "obligation_evbd_bytes".to_string(),
                Json::Int(ob.evbd_slab.len() as i128),
            );
            m.insert(
                "obligation_evbd_sha256".to_string(),
                Json::Str(ob.evbd_sha256_hex),
            );
            if let Some(blob_vec) = blobs {
                let cert_idx = blob_vec.len();
                blob_vec.push(BinaryBlob {
                    role: cert_role,
                    bytes: art.bytes,
                });
                m.insert("cert_blob_index".to_string(), Json::Int(cert_idx as i128));
                let evbd_idx = blob_vec.len();
                blob_vec.push(BinaryBlob {
                    role: evbd_role,
                    bytes: ob.evbd_slab,
                });
                m.insert(
                    "obligation_evbd_blob_index".to_string(),
                    Json::Int(evbd_idx as i128),
                );
            } else {
                m.insert(
                    "cert_b64".to_string(),
                    Json::Str(crate::bindag::encode_base64(&art.bytes)),
                );
                m.insert(
                    "obligation_evbd_b64".to_string(),
                    Json::Str(crate::bindag::encode_base64(&ob.evbd_slab)),
                );
            }
        }
        crate::bv_cert::CertOutcome::Unsupported(reason) => {
            m.insert(
                "cert_status".to_string(),
                Json::Str("unsupported".to_string()),
            );
            m.insert("cert_reason".to_string(), Json::Str(reason));
        }
        crate::bv_cert::CertOutcome::BudgetExceeded(reason) => {
            m.insert(
                "cert_status".to_string(),
                Json::Str("budget_exceeded".to_string()),
            );
            m.insert("cert_reason".to_string(), Json::Str(reason));
        }
        crate::bv_cert::CertOutcome::NotApplicable => {
            m.insert(
                "cert_status".to_string(),
                Json::Str("not_applicable".to_string()),
            );
        }
        crate::bv_cert::CertOutcome::Timeout => {
            m.insert("cert_status".to_string(), Json::Str("timeout".to_string()));
        }
    }
}

fn format_obligation_cert_json_with_blobs(
    ob: crate::smt2_parser::ObligationCert,
    cert_role: &'static str,
    evbd_role: &'static str,
    blobs: Option<&mut Vec<BinaryBlob>>,
) -> Json {
    let mut m = BTreeMap::new();
    insert_obligation_cert_fields_with_blobs(&mut m, ob, cert_role, evbd_role, blobs);
    Json::Object(m)
}

pub fn handle_request_json(input: &str, bitwuzla: Option<&BitwuzlaWorker>) -> String {
    handle_request_with_blobs(input, bitwuzla, false, false).json
}

pub(crate) fn handle_request_with_blobs(
    input: &str,
    bitwuzla: Option<&BitwuzlaWorker>,
    allow_binary: bool,
    allow_memfd: bool,
) -> FramedReply {
    match handle_request_inner(input, bitwuzla, allow_binary, allow_memfd) {
        Ok((val, framing, blobs, req_id)) => FramedReply {
            json: val.to_json_string(),
            framing,
            blobs,
            req_id,
        },
        Err(msg) => {
            let mut m = BTreeMap::new();
            m.insert("ok".to_string(), Json::Bool(false));
            m.insert("error".to_string(), Json::Str(msg));
            FramedReply {
                json: Json::Object(m).to_json_string(),
                framing: CertFraming::Base64,
                blobs: Vec::new(),
                req_id: None,
            }
        }
    }
}

fn handle_request_inner(
    input: &str,
    bitwuzla: Option<&BitwuzlaWorker>,
    allow_binary: bool,
    allow_memfd: bool,
) -> Result<(Json, CertFraming, Vec<BinaryBlob>, Option<u64>), String> {
    let root = parse_json(input)?;
    let obj = root.as_obj()?;
    let cmd = match obj.get("cmd") {
        Some(cmd) => cmd.as_str()?,
        None if obj.contains_key("op") => obj["op"].as_str()?,
        None => return Err("request missing 'cmd'".into()),
    };
    let req_id = obj.get("req_id").map(|v| v.as_u64()).transpose()?;
    let framing = parse_cert_framing(obj, allow_binary, allow_memfd)?;

    let mut blobs: Vec<BinaryBlob> = Vec::new();
    let json = (|| -> Result<Json, String> {
    match cmd {
        "ping" => {
            let mut m = BTreeMap::new();
            m.insert("ok".to_string(), Json::Bool(true));
            m.insert("solver".to_string(), Json::Str("pare-bv-sat".to_string()));
            m.insert("evbd_v1".to_string(), Json::Bool(true));
            m.insert("cut_plan_hard_cap".to_string(), Json::Bool(true));
            m.insert("lrat_cert_v1".to_string(), Json::Bool(true));
            m.insert("discovery_lrat_cert_v1".to_string(), Json::Bool(true));
            m.insert("binary_cert_framing_v1".to_string(), Json::Bool(true));
            for capability in [
                "proof_synth_v1", "mus_mcs_v1", "backbone_equiv_v1",
                "craig_interpolate_v1", "cegis_cost_and_split_v1",
            ] {
                m.insert(capability.into(), Json::Bool(true));
            }
            m.insert("lrat_bve_trim_v1".to_string(), Json::Bool(true));
            m.insert("bitwuzla_connected".to_string(), Json::Bool(bitwuzla.is_some()));
            m.insert(
                "default_threads".to_string(),
                Json::Int(DEFAULT_MAX_THREADS.load(Ordering::Relaxed) as i128),
            );
            Ok(Json::Object(m))
        }
        "classify" => {
            let orig = json_to_expr(obj.get("orig").ok_or("missing 'orig'")?)?;
            let cand = json_to_expr(obj.get("cand").ok_or("missing 'cand'")?)?;
            let width = obj.get("width").map(|v| v.as_u64()).transpose()?.unwrap_or(32) as usize;
            let d = classify_query(&orig, &cand, width);
            let mut m = BTreeMap::new();
            m.insert("ok".to_string(), Json::Bool(true));
            m.insert("route".to_string(), Json::Str(route_str(d.route).to_string()));
            m.insert("reason".to_string(), Json::Str(d.reason.to_string()));
            m.insert("ast_nodes".to_string(), Json::Int(d.ast_nodes as i128));
            m.insert("symbolic_muls".to_string(), Json::Int(d.symbolic_muls as i128));
            m.insert("has_symbolic_div_rem".to_string(), Json::Bool(d.has_symbolic_div_rem));
            m.insert("mul_under_nonlinear".to_string(), Json::Bool(d.mul_under_nonlinear));
            Ok(Json::Object(m))
        }
        "export_smt2" => {
            let orig = json_to_expr(obj.get("orig").ok_or("missing 'orig'")?)?;
            let cand = json_to_expr(obj.get("cand").ok_or("missing 'cand'")?)?;
            let guard = json_to_guard(obj.get("guard"))?;
            let width = obj.get("width").map(|v| v.as_u64()).transpose()?.unwrap_or(32) as u32;
            let smt2 = export_equiv_smt2(&orig, &cand, &guard, width);
            let sha = sha256_hex(smt2.as_bytes());
            let mut m = BTreeMap::new();
            m.insert("ok".to_string(), Json::Bool(true));
            m.insert("smt2".to_string(), Json::Str(smt2));
            m.insert("sha256".to_string(), Json::Str(sha));
            Ok(Json::Object(m))
        }
        "prove_equiv" => {
            let orig = json_to_expr(obj.get("orig").ok_or("missing 'orig'")?)?;
            let cand = json_to_expr(obj.get("cand").ok_or("missing 'cand'")?)?;
            let guard = json_to_guard(obj.get("guard"))?;
            let width = obj.get("width").map(|v| v.as_u64()).transpose()?.unwrap_or(32) as usize;
            let drat = obj.get("drat").map(|v| v.as_bool()).transpose()?.unwrap_or(false);
            let consensus = obj.get("consensus").map(|v| v.as_bool()).transpose()?.unwrap_or(false);
            let emit_smt2 = obj.get("emit_smt2").map(|v| v.as_bool()).transpose()?.unwrap_or(false);
            let timeout_ms = obj.get("timeout_ms").map(|v| v.as_u64()).transpose()?.unwrap_or(5000);
            let allow_drat_fb = obj
                .get("allow_drat_fallback")
                .map(|v| v.as_bool())
                .transpose()?
                .unwrap_or(false);

            let mut m = BTreeMap::new();
            m.insert("ok".to_string(), Json::Bool(true));

            if consensus {
                let bz = bitwuzla.ok_or(
                    "consensus=true requested, but no Bitwuzla worker configured (pass --bitwuzla or PARE_BITWUZLA_PY)",
                )?;
                let verdict = certify_equiv_consensus(
                    &orig,
                    &cand,
                    &guard,
                    width,
                    bz,
                    timeout_ms,
                    allow_drat_fb,
                )?;
                match verdict {
                    ConsensusVerdict::AdmittedDualUnsat {
                        route,
                        smt2_sha256,
                        pare_us,
                        bitwuzla_us,
                    } => {
                        m.insert("status".to_string(), Json::Str("unsat".to_string()));
                        m.insert("consensus".to_string(), Json::Str("dual_unsat".to_string()));
                        m.insert("route".to_string(), Json::Str(route_str(route.route).to_string()));
                        m.insert("smt2_sha256".to_string(), Json::Str(smt2_sha256));
                        m.insert("pare_ms".to_string(), Json::Float(pare_us as f64 / 1000.0));
                        m.insert("bitwuzla_ms".to_string(), Json::Float(bitwuzla_us as f64 / 1000.0));
                    }
                    ConsensusVerdict::AdmittedDratFallback {
                        route,
                        smt2_sha256,
                        pare_us,
                        bitwuzla_us,
                    } => {
                        m.insert("status".to_string(), Json::Str("unsat".to_string()));
                        m.insert("consensus".to_string(), Json::Str("drat_fallback".to_string()));
                        m.insert("route".to_string(), Json::Str(route_str(route.route).to_string()));
                        m.insert("smt2_sha256".to_string(), Json::Str(smt2_sha256));
                        m.insert("pare_ms".to_string(), Json::Float(pare_us as f64 / 1000.0));
                        m.insert("bitwuzla_ms".to_string(), Json::Float(bitwuzla_us as f64 / 1000.0));
                    }
                    ConsensusVerdict::RejectedSat {
                        route,
                        solver,
                        model,
                        elapsed_us,
                    } => {
                        m.insert("status".to_string(), Json::Str("sat".to_string()));
                        m.insert("solver".to_string(), Json::Str(solver.to_string()));
                        m.insert("route".to_string(), Json::Str(route_str(route.route).to_string()));
                        m.insert("counterexample".to_string(), model_to_json(&model));
                        m.insert("elapsed_ms".to_string(), Json::Float(elapsed_us as f64 / 1000.0));
                    }
                    ConsensusVerdict::RejectedInconclusive { route, .. } => {
                        m.insert("status".to_string(), Json::Str("unknown".to_string()));
                        m.insert("consensus".to_string(), Json::Str("inconclusive".to_string()));
                        m.insert("route".to_string(), Json::Str(route_str(route.route).to_string()));
                    }
                    ConsensusVerdict::SoundnessAlarm { culprit, smt2, .. } => {
                        m.insert("status".to_string(), Json::Str("soundness_alarm".to_string()));
                        m.insert("culprit".to_string(), Json::Str(culprit.to_string()));
                        m.insert("smt2".to_string(), Json::Str(smt2));
                    }
                }
            } else if drat {
                let t0 = Instant::now();
                let res = prove_equiv(&orig, &cand, &guard, width, true)?;
                let elapsed_ms = t0.elapsed().as_micros() as f64 / 1000.0;
                m.insert("solver".to_string(), Json::Str("pare-bv-sat+drat".to_string()));
                m.insert("elapsed_ms".to_string(), Json::Float(elapsed_ms));
                match res {
                    BvResult::Unsat => {
                        m.insert("status".to_string(), Json::Str("unsat".to_string()));
                    }
                    BvResult::Sat(model) => {
                        m.insert("status".to_string(), Json::Str("sat".to_string()));
                        m.insert("counterexample".to_string(), model_to_json(&model));
                    }
                    BvResult::Unknown => {
                        m.insert("status".to_string(), Json::Str("unknown".to_string()));
                    }
                }
            } else {
                let (res, decision, solver, us) =
                    search_equiv_routed(&orig, &cand, &guard, width, bitwuzla, timeout_ms)?;
                m.insert("route".to_string(), Json::Str(route_str(decision.route).to_string()));
                m.insert("route_reason".to_string(), Json::Str(decision.reason.to_string()));
                m.insert("solver".to_string(), Json::Str(solver.to_string()));
                m.insert("elapsed_ms".to_string(), Json::Float(us as f64 / 1000.0));
                match res {
                    BvResult::Unsat => {
                        m.insert("status".to_string(), Json::Str("unsat".to_string()));
                    }
                    BvResult::Sat(model) => {
                        m.insert("status".to_string(), Json::Str("sat".to_string()));
                        m.insert("counterexample".to_string(), model_to_json(&model));
                    }
                    BvResult::Unknown => {
                        m.insert("status".to_string(), Json::Str("unknown".to_string()));
                    }
                }
            }

            if emit_smt2 {
                let smt2 = export_equiv_smt2(&orig, &cand, &guard, width as u32);
                let sha = sha256_hex(smt2.as_bytes());
                m.insert("smt2_sha256".to_string(), Json::Str(sha));
                m.insert("smt2".to_string(), Json::Str(smt2));
            }
            Ok(Json::Object(m))
        }
        "superoptimize" => {
            let expr = json_to_expr(obj.get("expr").ok_or("missing 'expr'")?)?;
            let roles_arr = obj.get("roles").ok_or("missing 'roles'")?.as_array()?;
            let mut role_strings = Vec::with_capacity(roles_arr.len());
            for r in roles_arr {
                role_strings.push(r.as_str()?.to_string());
            }
            let roles_refs: Vec<&str> = role_strings.iter().map(String::as_str).collect();
            let cegis_rounds = obj
                .get("cegis_rounds")
                .map(|v| v.as_u64())
                .transpose()?
                .unwrap_or(4) as usize;
            let drat = obj.get("drat").map(|v| v.as_bool()).transpose()?.unwrap_or(false);
            let consensus = obj.get("consensus").map(|v| v.as_bool()).transpose()?.unwrap_or(false);
            let timeout_ms = obj.get("timeout_ms").map(|v| v.as_u64()).transpose()?.unwrap_or(5000);

            let res = superoptimize(&expr, &roles_refs, cegis_rounds, drat)?;

            // Optional dual-solver consensus admission gate on the winning rewrite + guards!
            let mut admission_records = Vec::new();
            if consensus {
                let bz = bitwuzla.ok_or(
                    "consensus=true requested, but no Bitwuzla worker configured",
                )?;
                let best_v = certify_equiv_consensus(&expr, &res.best, &Guard::Always, 32, bz, timeout_ms, true)?;
                admission_records.push(verdict_summary_json("best", best_v)?);
                for g in &res.guards {
                    let gv = certify_equiv_consensus(&expr, &g.expr, &g.guard, 32, bz, timeout_ms, true)?;
                    admission_records.push(verdict_summary_json(&g.name, gv)?);
                }
            }

            let mut m = BTreeMap::new();
            m.insert("ok".to_string(), Json::Bool(true));
            m.insert("original".to_string(), expr_to_json(&res.original));
            m.insert(
                "original_cost".to_string(),
                Json::Array(vec![
                    Json::Int(res.original_cost.0 as i128),
                    Json::Int(res.original_cost.1 as i128),
                    Json::Int(res.original_cost.2 as i128),
                ]),
            );
            m.insert("best".to_string(), expr_to_json(&res.best));
            m.insert(
                "best_cost".to_string(),
                Json::Array(vec![
                    Json::Int(res.best_cost.0 as i128),
                    Json::Int(res.best_cost.1 as i128),
                    Json::Int(res.best_cost.2 as i128),
                ]),
            );
            m.insert("best_effect".to_string(), Json::Str(res.best_effect.to_string()));
            m.insert("improved".to_string(), Json::Bool(res.improved));
            m.insert(
                "search_time_ms".to_string(),
                Json::Float(res.search_time_us as f64 / 1000.0),
            );

            let guards_json: Vec<Json> = res
                .guards
                .iter()
                .map(|g| {
                    let mut gm = BTreeMap::new();
                    gm.insert("name".to_string(), Json::Str(g.name.clone()));
                    gm.insert("guard".to_string(), guard_to_json(&g.guard));
                    gm.insert("expr".to_string(), expr_to_json(&g.expr));
                    gm.insert("effect".to_string(), Json::Str(g.effect.to_string()));
                    gm.insert(
                        "cost".to_string(),
                        Json::Array(vec![
                            Json::Int(g.cost.0 as i128),
                            Json::Int(g.cost.1 as i128),
                            Json::Int(g.cost.2 as i128),
                        ]),
                    );
                    gm.insert("proof_time_ms".to_string(), Json::Float(g.proof_time_us as f64 / 1000.0));
                    Json::Object(gm)
                })
                .collect();
            m.insert("guards".to_string(), Json::Array(guards_json));

            let cexs: Vec<Json> = res
                .cegis_counterexamples
                .iter()
                .map(|&(d, s, k)| Json::Array(vec![Json::Int(d as i128), Json::Int(s as i128), Json::Int(k as i128)]))
                .collect();
            m.insert("cegis_counterexamples".to_string(), Json::Array(cexs));

            if consensus {
                m.insert("admission".to_string(), Json::Array(admission_records));
            }
            Ok(Json::Object(m))
        }
        "discover_fold" => {
            let step = json_to_expr(obj.get("step").ok_or("missing 'step'")?)?;
            let drat = obj.get("drat").map(|v| v.as_bool()).transpose()?.unwrap_or(false);
            let res = discover_fold(&step, drat)?;
            let mut m = BTreeMap::new();
            m.insert("ok".to_string(), Json::Bool(true));
            m.insert(
                "absorber".to_string(),
                match res.absorber {
                    None => Json::Null,
                    Some(Absorber::ParamK) => Json::Str("k".to_string()),
                    Some(Absorber::Lit(c)) => Json::Int(c as i128),
                },
            );
            m.insert(
                "merge".to_string(),
                match res.merge {
                    None => Json::Null,
                    Some(op) => Json::Str(op.name().to_string()),
                },
            );
            m.insert("elapsed_ms".to_string(), Json::Float(res.elapsed_us as f64 / 1000.0));
            m.insert("sat_queries".to_string(), Json::Int(res.sat_queries as i128));
            m.insert(
                "concrete_rejections".to_string(),
                Json::Int(res.concrete_rejections as i128),
            );
            Ok(Json::Object(m))
        }
        "steady_input" => {
            let step = json_to_expr(obj.get("step").ok_or("missing 'step'")?)?;
            let init = match obj.get("init") {
                None | Some(Json::Null) => None,
                Some(Json::Int(n)) if *n >= 0 => Some(*n as u64),
                _ => None,
            };
            let stop = match obj.get("stop") {
                None | Some(Json::Null) => None,
                Some(Json::Str(s)) if s == "k" => Some(Absorber::ParamK),
                Some(Json::Int(n)) if *n >= 0 => Some(Absorber::Lit(*n as u64)),
                _ => return Err("stop must be null, \"k\", or a u32 literal".to_string()),
            };
            let w = steady_input(&step, init, stop.as_ref());
            let mut m = BTreeMap::new();
            m.insert("ok".to_string(), Json::Bool(true));
            m.insert(
                "witness".to_string(),
                match w {
                    None => Json::Null,
                    Some((a, k, e)) => {
                        Json::Array(vec![Json::Int(a as i128), Json::Int(k as i128), Json::Int(e as i128)])
                    }
                },
            );
            Ok(Json::Object(m))
        }
        "solve_smt2" => {
            let smt2 = obj.get("smt2").ok_or("missing 'smt2'")?.as_str()?;
            let timeout_ms = obj.get("timeout_ms").map(|v| v.as_u64()).transpose()?.unwrap_or(15_000);
            let produce_model = obj
                .get("produce_model")
                .map(|v| v.as_bool())
                .transpose()?
                .unwrap_or(true);
            let enable_fraig = obj.get("fraig").map(|v| v.as_bool()).transpose()?.unwrap_or(true);
            let emit_cuts = obj
                .get("emit_cuts")
                .map(|v| v.as_bool())
                .transpose()?
                .unwrap_or(false);
            let max_threads = obj
                .get("max_threads")
                .map(|v| v.as_u64())
                .transpose()?
                .map(|n| n as usize)
                .unwrap_or_else(|| DEFAULT_MAX_THREADS.load(Ordering::Relaxed));
            let cut_opts = parse_cut_plan_options(obj)?;

            let res = crate::smt2_parser::solve_smt2_with_options(
                smt2,
                timeout_ms,
                produce_model,
                enable_fraig,
                emit_cuts,
                max_threads,
                cut_opts,
            )?;
            let req_id = obj.get("req_id").map(|v| v.as_u64()).transpose()?;
            Ok(format_solve_result_json(res, produce_model, emit_cuts, req_id))
        }
        "solve_bindag" => {
            let slab = if let Some(p) = obj
                .get("path")
                .or_else(|| obj.get("memfd_path"))
                .map(|v| v.as_str())
                .transpose()?
            {
                crate::bindag::load_slab_from_path(p)?
            } else if let Some(fd) = obj.get("fd").map(|v| v.as_u64()).transpose()? {
                let exact_len = obj
                    .get("slab_bytes")
                    .map(|v| v.as_u64())
                    .transpose()?
                    .map(|n| n as usize);
                crate::bindag::load_slab_from_fd(fd as i32, exact_len)?
            } else if let Some(b64) = obj
                .get("evbd_b64")
                .or_else(|| obj.get("slab_b64"))
                .map(|v| v.as_str())
                .transpose()?
            {
                crate::bindag::SlabBuf::Owned(crate::bindag::decode_base64(b64)?)
            } else if let Some(hex) = obj
                .get("evbd_hex")
                .or_else(|| obj.get("slab_hex"))
                .map(|v| v.as_str())
                .transpose()?
            {
                crate::bindag::SlabBuf::Owned(crate::bindag::decode_hex(hex)?)
            } else {
                return Err(
                    "solve_bindag requires one of 'path', 'memfd_path', 'fd', 'evbd_b64', or 'evbd_hex'"
                        .to_string(),
                );
            };

            let timeout_ms = obj.get("timeout_ms").map(|v| v.as_u64()).transpose()?.unwrap_or(15_000);
            let produce_model = obj
                .get("produce_model")
                .map(|v| v.as_bool())
                .transpose()?
                .unwrap_or(true);
            let enable_fraig = obj.get("fraig").map(|v| v.as_bool()).transpose()?.unwrap_or(true);
            let emit_cuts = obj
                .get("emit_cuts")
                .map(|v| v.as_bool())
                .transpose()?
                .unwrap_or(false);
            let (emit_cert, cert_max_bytes) = parse_emit_cert_opts(obj)?;
            let max_threads = obj
                .get("max_threads")
                .map(|v| v.as_u64())
                .transpose()?
                .map(|n| n as usize)
                .unwrap_or_else(|| DEFAULT_MAX_THREADS.load(Ordering::Relaxed));
            let cut_opts = parse_cut_plan_options(obj)?;
            let req_id = obj.get("req_id").map(|v| v.as_u64()).transpose()?;

            if emit_cert {
                let res = crate::bv_cert::solve_evbd_certified(
                    slab.as_slice(),
                    timeout_ms,
                    produce_model,
                    enable_fraig,
                    emit_cuts,
                    max_threads,
                    cut_opts,
                    cert_max_bytes,
                )?;
                let (j, b) = format_certified_solve_result_with_blobs(
                    res,
                    produce_model,
                    emit_cuts,
                    req_id,
                    framing,
                );
                blobs = b;
                return Ok(j);
            }

            let res = crate::bindag::solve_evbd_with_options(
                slab.as_slice(),
                timeout_ms,
                produce_model,
                enable_fraig,
                emit_cuts,
                max_threads,
                cut_opts,
            )?;
            Ok(format_solve_result_json(res, produce_model, emit_cuts, req_id))
        }
        "session_open" => {
            let t0 = std::time::Instant::now();
            let base_smt2 = obj
                .get("smt2")
                .map(|v| v.as_str())
                .transpose()?
                .unwrap_or("");
            let mut sess = crate::smt2_parser::Smt2Session::new();
            if !base_smt2.is_empty() {
                sess.exec_smt2(base_smt2, 0, false)?;
            }
            let aig_nodes = sess.aig_nodes();
            let depth = sess.depth();
            let id = next_session_id();
            sessions().lock().unwrap().insert(id, sess);
            let mut m = BTreeMap::new();
            m.insert("ok".to_string(), Json::Bool(true));
            m.insert("session_id".to_string(), Json::Int(id as i128));
            m.insert("aig_nodes".to_string(), Json::Int(aig_nodes as i128));
            m.insert("depth".to_string(), Json::Int(depth as i128));
            m.insert(
                "elapsed_ms".to_string(),
                Json::Float(t0.elapsed().as_micros() as f64 / 1000.0),
            );
            Ok(Json::Object(m))
        }
        "session_exec" => {
            let t0 = std::time::Instant::now();
            let sid = obj.get("session_id").ok_or("missing 'session_id'")?.as_u64()?;
            let smt2 = obj.get("smt2").ok_or("missing 'smt2'")?.as_str()?;
            let timeout_ms = obj.get("timeout_ms").map(|v| v.as_u64()).transpose()?.unwrap_or(5_000);
            let produce_model = obj
                .get("produce_model")
                .map(|v| v.as_bool())
                .transpose()?
                .unwrap_or(false);
            let mut guard = sessions().lock().unwrap();
            let sess = guard
                .get_mut(&sid)
                .ok_or_else(|| format!("unknown session_id {sid}"))?;
            let results = sess.exec_smt2(smt2, timeout_ms, produce_model)?;
            let aig_nodes = sess.aig_nodes();
            let depth = sess.depth();
            let last_status = results.last().map(|r| status_to_str(r.status));
            let res_json: Vec<Json> = results
                .into_iter()
                .map(|r| session_check_to_json(r, produce_model))
                .collect();
            let mut m = BTreeMap::new();
            m.insert("ok".to_string(), Json::Bool(true));
            if let Some(st) = last_status {
                m.insert("status".to_string(), Json::Str(st.to_string()));
            }
            m.insert("results".to_string(), Json::Array(res_json));
            m.insert("aig_nodes".to_string(), Json::Int(aig_nodes as i128));
            m.insert("depth".to_string(), Json::Int(depth as i128));
            m.insert(
                "elapsed_ms".to_string(),
                Json::Float(t0.elapsed().as_micros() as f64 / 1000.0),
            );
            Ok(Json::Object(m))
        }
        "session_batch" => {
            let t0 = std::time::Instant::now();
            let sid = obj.get("session_id").ok_or("missing 'session_id'")?.as_u64()?;
            let q_arr = obj.get("queries").ok_or("missing 'queries'")?.as_array()?;
            let mut queries = Vec::with_capacity(q_arr.len());
            for item in q_arr {
                queries.push(item.as_str()?.to_string());
            }
            let timeout_ms = obj.get("timeout_ms").map(|v| v.as_u64()).transpose()?.unwrap_or(5_000);
            let produce_model = obj
                .get("produce_model")
                .map(|v| v.as_bool())
                .transpose()?
                .unwrap_or(false);
            let mut guard = sessions().lock().unwrap();
            let sess = guard
                .get_mut(&sid)
                .ok_or_else(|| format!("unknown session_id {sid}"))?;
            let results = sess.check_batch(&queries, timeout_ms, produce_model)?;
            let aig_nodes = sess.aig_nodes();
            let res_json: Vec<Json> = results
                .into_iter()
                .map(|r| session_check_to_json(r, produce_model))
                .collect();
            let mut m = BTreeMap::new();
            m.insert("ok".to_string(), Json::Bool(true));
            m.insert("results".to_string(), Json::Array(res_json));
            m.insert("aig_nodes".to_string(), Json::Int(aig_nodes as i128));
            m.insert(
                "elapsed_ms".to_string(),
                Json::Float(t0.elapsed().as_micros() as f64 / 1000.0),
            );
            Ok(Json::Object(m))
        }
        "session_close" => {
            let sid = obj.get("session_id").ok_or("missing 'session_id'")?.as_u64()?;
            let removed = sessions().lock().unwrap().remove(&sid).is_some();
            let mut m = BTreeMap::new();
            m.insert("ok".to_string(), Json::Bool(true));
            m.insert("closed".to_string(), Json::Bool(removed));
            Ok(Json::Object(m))
        }
        "check_assumptions" => {
            let t0 = std::time::Instant::now();
            let base_smt2 = obj.get("smt2").ok_or("missing 'smt2'")?.as_str()?;
            let q_arr = obj.get("queries").ok_or("missing 'queries'")?.as_array()?;
            let mut queries = Vec::with_capacity(q_arr.len());
            for item in q_arr {
                queries.push(item.as_str()?.to_string());
            }
            let timeout_ms = obj
                .get("timeout_ms")
                .map(|v| v.as_u64())
                .transpose()?
                .unwrap_or(5_000);
            let produce_model = obj
                .get("produce_model")
                .map(|v| v.as_bool())
                .transpose()?
                .unwrap_or(false);
            let mut sess = crate::smt2_parser::Smt2Session::new();
            if !base_smt2.is_empty() {
                sess.exec_smt2(base_smt2, timeout_ms, false)?;
            }
            let results = sess.check_batch(&queries, timeout_ms, produce_model)?;
            let aig_nodes = sess.aig_nodes();
            let res_json: Vec<Json> = results
                .into_iter()
                .map(|r| session_check_to_json(r, produce_model))
                .collect();
            let mut m = BTreeMap::new();
            m.insert("ok".to_string(), Json::Bool(true));
            m.insert("results".to_string(), Json::Array(res_json));
            m.insert("aig_nodes".to_string(), Json::Int(aig_nodes as i128));
            m.insert(
                "elapsed_ms".to_string(),
                Json::Float(t0.elapsed().as_micros() as f64 / 1000.0),
            );
            Ok(Json::Object(m))
        }
        "abduce_guard" => {
            let t_req = std::time::Instant::now();
            let base_smt2 = obj.get("smt2").ok_or("missing 'smt2'")?.as_str()?;
            let bad = obj.get("bad").ok_or("missing 'bad'")?.as_str()?;
            let var = obj.get("var").ok_or("missing 'var'")?.as_str()?;
            let mode = obj
                .get("mode")
                .map(|v| v.as_str())
                .transpose()?
                .unwrap_or("ule");
            let timeout_ms = obj
                .get("timeout_ms")
                .map(|v| v.as_u64())
                .transpose()?
                .unwrap_or(5_000);
            let var2 = obj.get("var2").map(Json::as_str).transpose()?;
            let (emit_cert, max_cert_bytes) = parse_emit_cert_opts(obj)?;
            let res = crate::smt2_parser::abduce_guard(
                base_smt2, bad, var, mode, var2, timeout_ms,
            )?;
            let cert_opt = if emit_cert {
                if res.non_vacuous
                    && let Some(ref g) = res.guard_smt2
                {
                    let t_cert = std::time::Instant::now();
                    let ob = match remaining_ms_from_start(t_req, timeout_ms) {
                        Some(rem_ms) => crate::smt2_parser::certify_abduce_guard(
                            base_smt2,
                            bad,
                            g,
                            rem_ms,
                            max_cert_bytes,
                        )?,
                        None => crate::smt2_parser::ObligationCert::timeout(),
                    };
                    Some((ob, t_cert.elapsed().as_micros()))
                } else {
                    None
                }
            } else {
                None
            };
            let mut m = BTreeMap::new();
            m.insert("ok".to_string(), Json::Bool(true));
            m.insert("status".to_string(), Json::Str(res.status.to_string()));
            m.insert("non_vacuous".into(), Json::Bool(res.non_vacuous));
            if let Some(g) = res.guard_smt2 {
                m.insert("guard_smt2".to_string(), Json::Str(g));
            }
            if let Some(b) = res.bound {
                m.insert("bound".to_string(), Json::Int(b as i128));
            }
            if let Some(bh) = res.bound_hex {
                m.insert("bound_hex".to_string(), Json::Str(bh));
            }
            m.insert("exact".to_string(), Json::Bool(res.exact));
            m.insert("sat_queries".to_string(), Json::Int(res.sat_queries as i128));
            m.insert(
                "elapsed_ms".to_string(),
                Json::Float(if emit_cert {
                    t_req.elapsed().as_micros() as f64 / 1000.0
                } else {
                    res.elapsed_us as f64 / 1000.0
                }),
            );
            if let Some(reason) = res.reason {
                m.insert("reason".to_string(), Json::Str(reason));
            }
            if emit_cert {
                let blob_sink = if framing != CertFraming::Base64 {
                    Some(&mut blobs)
                } else {
                    None
                };
                if let Some((ob, cert_us)) = cert_opt {
                    insert_obligation_cert_fields_with_blobs(
                        &mut m,
                        ob,
                        "cert",
                        "obligation_evbd",
                        blob_sink,
                    );
                    m.insert(
                        "cert_elapsed_ms".to_string(),
                        Json::Float(cert_us as f64 / 1000.0),
                    );
                } else {
                    m.insert(
                        "cert_status".to_string(),
                        Json::Str("not_applicable".to_string()),
                    );
                }
                attach_binary_blobs_metadata(&mut m, framing, &blobs);
            }
            Ok(Json::Object(m))
        }
        "abduce_invariant" => {
            use crate::smt2_parser::{AbduceInvariantRequest, PhiVar, abduce_invariant};
            let t_req = std::time::Instant::now();
            let mut phi_vars = Vec::new();
            for item in obj.get("phi_vars").ok_or("missing 'phi_vars'")?.as_array()? {
                let (name, next, width) = match item {
                    Json::Object(v) => (
                        v.get("name").ok_or("missing phi name")?,
                        v.get("next_name").ok_or("missing phi next_name")?,
                        v.get("width").ok_or("missing phi width")?,
                    ),
                    Json::Array(a) if a.len() == 3 => (&a[0], &a[1], &a[2]),
                    _ => return Err("expected phi object or [name, next_name, width]".into()),
                };
                phi_vars.push(PhiVar {
                    name: name.as_str()?.into(),
                    next_name: next.as_str()?.into(),
                    width: usize::try_from(width.as_u64()?).map_err(|_| "invalid phi width")?,
                });
            }
            let mut candidate_preds = Vec::new();
            if let Some(preds) = obj.get("candidate_preds") {
                for pred in preds.as_array()? {
                    candidate_preds.push(pred.as_str()?.to_owned());
                }
            }
            let timeout_ms = obj.get("timeout_ms").map(Json::as_u64).transpose()?.unwrap_or(5000);
            let (emit_cert, max_cert_bytes) = parse_emit_cert_opts(obj)?;
            let req = AbduceInvariantRequest {
                base_smt2: obj.get("base_smt2").map(Json::as_str).transpose()?.unwrap_or("").into(),
                init_smt2: obj.get("init_smt2").ok_or("missing 'init_smt2'")?.as_str()?.into(),
                step_smt2: obj.get("step_smt2").ok_or("missing 'step_smt2'")?.as_str()?.into(),
                exit_smt2: obj.get("exit_smt2").map(Json::as_str).transpose()?.unwrap_or("").into(),
                bad_smt2: obj.get("bad_smt2").ok_or("missing 'bad_smt2'")?.as_str()?.into(),
                phi_vars,
                candidate_preds,
                timeout_ms,
            };
            let res = abduce_invariant(&req)?;
            let cert_bundle_opt = if emit_cert && res.status == "proved" {
                let t_cert = std::time::Instant::now();
                let bundle = match remaining_ms_from_start(t_req, timeout_ms) {
                    Some(rem_ms) => crate::smt2_parser::certify_abduce_invariant(
                        &req,
                        &res.predicates,
                        rem_ms,
                        max_cert_bytes,
                    )?,
                    None => crate::smt2_parser::InvariantCertBundle {
                        init: crate::smt2_parser::ObligationCert::timeout(),
                        inductive: crate::smt2_parser::ObligationCert::timeout(),
                        safety: crate::smt2_parser::ObligationCert::timeout(),
                    },
                };
                Some((bundle, t_cert.elapsed().as_micros()))
            } else {
                None
            };
            let mut m = BTreeMap::from([
                ("ok".into(), Json::Bool(true)),
                ("status".into(), Json::Str(res.status.into())),
                ("non_vacuous".into(), Json::Bool(res.non_vacuous)),
                ("predicates".into(), Json::Array(res.predicates.into_iter().map(Json::Str).collect())),
                ("rounds".into(), Json::Int(res.rounds as i128)),
                ("sat_queries".into(), Json::Int(res.sat_queries as i128)),
                (
                    "elapsed_ms".into(),
                    Json::Float(if emit_cert {
                        t_req.elapsed().as_micros() as f64 / 1000.0
                    } else {
                        res.elapsed_us as f64 / 1000.0
                    }),
                ),
            ]);
            if let Some(inv) = res.invariant_smt2 {
                m.insert("invariant_smt2".into(), Json::Str(inv));
            }
            if let Some(reason) = res.reason {
                m.insert("reason".into(), Json::Str(reason));
            }
            if emit_cert {
                if let Some((bundle, cert_us)) = cert_bundle_opt {
                    let mut all_certified = true;
                    let mut total_bytes: usize = 0;
                    let mut first_fail: Option<(&'static str, Option<String>)> = None;
                    for ob in [&bundle.init, &bundle.inductive, &bundle.safety] {
                        match &ob.outcome {
                            crate::bv_cert::CertOutcome::Certified(art) => {
                                total_bytes += art.bytes.len();
                            }
                            crate::bv_cert::CertOutcome::Unsupported(r) => {
                                all_certified = false;
                                if first_fail.is_none() {
                                    first_fail = Some(("unsupported", Some(r.clone())));
                                }
                            }
                            crate::bv_cert::CertOutcome::BudgetExceeded(r) => {
                                all_certified = false;
                                if first_fail.is_none() {
                                    first_fail = Some(("budget_exceeded", Some(r.clone())));
                                }
                            }
                            crate::bv_cert::CertOutcome::Timeout => {
                                all_certified = false;
                                if first_fail.is_none() {
                                    first_fail = Some(("timeout", None));
                                }
                            }
                            crate::bv_cert::CertOutcome::NotApplicable => {
                                all_certified = false;
                                if first_fail.is_none() {
                                    first_fail = Some(("not_applicable", None));
                                }
                            }
                        }
                    }
                    if all_certified {
                        m.insert("cert_status".into(), Json::Str("certified".into()));
                        m.insert("cert_format".into(), Json::Str("EVIS-CERT-v1".into()));
                        m.insert("cert_bytes".into(), Json::Int(total_bytes as i128));
                    } else if let Some((st, reason)) = first_fail {
                        m.insert("cert_status".into(), Json::Str(st.into()));
                        if let Some(r) = reason {
                            m.insert("cert_reason".into(), Json::Str(r));
                        }
                    }
                    let use_blobs = framing != CertFraming::Base64;
                    let mut certs_map = BTreeMap::new();
                    certs_map.insert(
                        "init".into(),
                        format_obligation_cert_json_with_blobs(
                            bundle.init,
                            "init_cert",
                            "init_evbd",
                            if use_blobs { Some(&mut blobs) } else { None },
                        ),
                    );
                    certs_map.insert(
                        "inductive".into(),
                        format_obligation_cert_json_with_blobs(
                            bundle.inductive,
                            "inductive_cert",
                            "inductive_evbd",
                            if use_blobs { Some(&mut blobs) } else { None },
                        ),
                    );
                    certs_map.insert(
                        "safety".into(),
                        format_obligation_cert_json_with_blobs(
                            bundle.safety,
                            "safety_cert",
                            "safety_evbd",
                            if use_blobs { Some(&mut blobs) } else { None },
                        ),
                    );
                    m.insert("certs".into(), Json::Object(certs_map));
                    m.insert(
                        "cert_elapsed_ms".into(),
                        Json::Float(cert_us as f64 / 1000.0),
                    );
                } else {
                    m.insert("cert_status".into(), Json::Str("not_applicable".into()));
                }
                attach_binary_blobs_metadata(&mut m, framing, &blobs);
            }
            Ok(Json::Object(m))
        }
        "extract_mus_mcs" | "extract_backbone_equiv" | "craig_interpolate" => {
            proof_synth::handle(cmd, obj, framing, &mut blobs)
        }
        "cegis_synth" => {
            let t_req = std::time::Instant::now();
            let parse_vars = |arr: &[Json], label: &str| -> Result<Vec<crate::smt2_parser::SynthVar>, String> {
                let mut out = Vec::with_capacity(arr.len());
                for item in arr {
                    match item {
                        Json::Object(o) => {
                            let name = o
                                .get("name")
                                .ok_or_else(|| format!("{label} entry missing 'name'"))?
                                .as_str()?
                                .to_string();
                            let width = if let Some(w) = o.get("width") {
                                w.as_u64()? as usize
                            } else if let Some(s) = o.get("sort") {
                                let st = s.as_str()?.trim();
                                if st.eq_ignore_ascii_case("bool") {
                                    0
                                } else {
                                    return Err(format!("{label} entry '{name}' has unsupported sort '{st}'; pass 'width'"));
                                }
                            } else {
                                return Err(format!("{label} entry '{name}' missing 'width'"));
                            };
                            out.push(crate::smt2_parser::SynthVar { name, width });
                        }
                        Json::Array(pair) if pair.len() == 2 => {
                            let name = pair[0].as_str()?.to_string();
                            let width = pair[1].as_u64()? as usize;
                            out.push(crate::smt2_parser::SynthVar { name, width });
                        }
                        _ => {
                            return Err(format!(
                                "{label} entries must be {{\"name\": ..., \"width\": ...}} or [name, width]"
                            ));
                        }
                    }
                }
                Ok(out)
            };

            let params = parse_vars(
                obj.get("params").ok_or("missing 'params'")?.as_array()?,
                "params",
            )?;
            let inputs = match obj.get("inputs") {
                Some(v) => parse_vars(v.as_array()?, "inputs")?,
                None => Vec::new(),
            };
            let helpers_smt2 = obj
                .get("helpers_smt2")
                .map(|v| v.as_str())
                .transpose()?
                .unwrap_or("")
                .to_string();
            let param_constraints_smt2 = obj
                .get("param_constraints_smt2")
                .map(|v| v.as_str())
                .transpose()?
                .unwrap_or("")
                .to_string();
            let precond_smt2 = obj
                .get("precond_smt2")
                .map(|v| v.as_str())
                .transpose()?
                .unwrap_or("")
                .to_string();
            let spec_smt2 = obj
                .get("spec_smt2")
                .ok_or("missing 'spec_smt2'")?
                .as_str()?
                .to_string();
            let sketch_smt2 = obj
                .get("sketch_smt2")
                .map(|v| v.as_str())
                .transpose()?
                .unwrap_or("")
                .to_string();
            let mut seed_inputs = Vec::new();
            if let Some(seeds_json) = obj.get("seed_inputs") {
                for s_item in seeds_json.as_array()? {
                    let s_obj = s_item.as_obj()?;
                    let mut map = BTreeMap::new();
                    for (k, v) in s_obj {
                        let raw = match v {
                            Json::Str(s) => s.clone(),
                            Json::Int(n) if *n >= 0 => n.to_string(),
                            Json::Bool(b) => b.to_string(),
                            _ => {
                                return Err(format!(
                                    "seed_inputs value for '{k}' must be string, nonnegative int, or bool"
                                ));
                            }
                        };
                        map.insert(k.clone(), raw);
                    }
                    seed_inputs.push(map);
                }
            }
            let max_rounds = obj
                .get("max_rounds")
                .map(|v| v.as_u64())
                .transpose()?
                .unwrap_or(64) as usize;
            let timeout_ms = obj
                .get("timeout_ms")
                .map(|v| v.as_u64())
                .transpose()?
                .unwrap_or(15_000);
            let max_threads = obj
                .get("max_threads")
                .map(|v| v.as_u64())
                .transpose()?
                .map(|n| n as usize)
                .unwrap_or_else(|| DEFAULT_MAX_THREADS.load(Ordering::Relaxed));
            let (emit_cert, max_cert_bytes) = parse_emit_cert_opts(obj)?;

            let req = crate::smt2_parser::CegisSynthRequest {
                params,
                inputs,
                helpers_smt2,
                param_constraints_smt2,
                precond_smt2,
                spec_smt2,
                sketch_smt2,
                seed_inputs,
                max_rounds,
                timeout_ms,
                max_threads,
            };
            let options = proof_synth::cegis_options(obj, &req)?;
            let candidate = crate::smt2_parser::proof_synth::synthesize(
                &req, options, emit_cert.then_some(max_cert_bytes),
            )?;
            let res = candidate.result;
            let cert_opt = candidate.cert;
            let mut m = BTreeMap::new();
            m.insert("ok".to_string(), Json::Bool(true));
            m.insert("status".to_string(), Json::Str(status_to_str(res.status).to_string()));
            if let Some(cost) = candidate.cost {
                m.insert("cost".into(), Json::Int(cost as i128));
                m.insert("optimal".into(), Json::Bool(candidate.optimal));
            }
            if let Some(split) = candidate.split {
                m.insert("split".into(), Json::Object(BTreeMap::from([
                    ("cond_smt2".into(), Json::Str(split.condition)),
                    ("params_true".into(), proof_synth::model_json(split.yes)),
                    ("params_false".into(), proof_synth::model_json(split.no)),
                ])));
            } else if res.status == crate::sat::SolveStatus::Sat {
                m.insert("params".into(), proof_synth::model_json(res.params));
            }
            m.insert("rounds".to_string(), Json::Int(res.rounds as i128));
            m.insert("cex_count".to_string(), Json::Int(res.cex_count as i128));
            m.insert(
                "elapsed_ms".to_string(),
                Json::Float(if emit_cert {
                    t_req.elapsed().as_micros() as f64 / 1000.0
                } else {
                    res.elapsed_us as f64 / 1000.0
                }),
            );
            if let Some(reason) = res.reason {
                m.insert("reason".to_string(), Json::Str(reason));
            }
            if emit_cert {
                let blob_sink = if framing != CertFraming::Base64 {
                    Some(&mut blobs)
                } else {
                    None
                };
                if let Some((ob, cert_us)) = cert_opt {
                    insert_obligation_cert_fields_with_blobs(
                        &mut m,
                        ob,
                        "cert",
                        "obligation_evbd",
                        blob_sink,
                    );
                    m.insert(
                        "cert_elapsed_ms".to_string(),
                        Json::Float(cert_us as f64 / 1000.0),
                    );
                } else {
                    m.insert(
                        "cert_status".to_string(),
                        Json::Str("not_applicable".to_string()),
                    );
                }
                if let Some((ob, examples)) = candidate.lower_bound {
                    m.insert("cert_optimal".into(), format_obligation_cert_json_with_blobs(
                        ob, "cert_optimal", "optimal_evbd",
                        (framing != CertFraming::Base64).then_some(&mut blobs),
                    ));
                    let rows = examples.into_iter().map(|row| {
                        Json::Array(row.into_iter().map(Json::Str).collect())
                    }).collect();
                    m.insert("optimality_inputs".into(), Json::Array(rows));
                }
                attach_binary_blobs_metadata(&mut m, framing, &blobs);
            }
            Ok(Json::Object(m))
        }
        other => Err(format!("unknown command '{other}'")),
    }
    })()?;

    let mut json = json;
    if framing != CertFraming::Base64 {
        if let Json::Object(ref mut m) = json {
            if !m.contains_key("cert_framing") {
                attach_binary_blobs_metadata(m, framing, &blobs);
            }
        }
    }
    Ok((json, framing, blobs, req_id))
}

fn parse_cut_plan_options(
    obj: &BTreeMap<String, Json>,
) -> Result<crate::smt2_parser::CutPlanOptions, String> {
    let mut cut_opts = crate::smt2_parser::CutPlanOptions::default();
    if let Some(v) = obj.get("coalesce_lane_group") {
        cut_opts.coalesce_lane_group = usize::try_from(v.as_u64()?)
            .map_err(|_| "coalesce_lane_group out of range".to_string())?;
    }
    if let Some(v) = obj.get("coalesce_max_steps") {
        cut_opts.coalesce_max_steps = usize::try_from(v.as_u64()?)
            .map_err(|_| "coalesce_max_steps out of range".to_string())?;
    }
    if let Some(v) = obj.get("hard_max_cut_steps") {
        cut_opts.hard_max_cut_steps = usize::try_from(v.as_u64()?)
            .map_err(|_| "hard_max_cut_steps out of range".to_string())?;
    }
    if let Some(v) = obj.get("max_cut_plan_bytes") {
        cut_opts.max_cut_plan_bytes = usize::try_from(v.as_u64()?)
            .map_err(|_| "max_cut_plan_bytes out of range".to_string())?;
    }
    Ok(cut_opts)
}

fn sessions() -> &'static std::sync::Mutex<std::collections::HashMap<u64, crate::smt2_parser::Smt2Session>> {
    static SESSIONS: std::sync::OnceLock<
        std::sync::Mutex<std::collections::HashMap<u64, crate::smt2_parser::Smt2Session>>,
    > = std::sync::OnceLock::new();
    SESSIONS.get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()))
}

fn next_session_id() -> u64 {
    static NEXT_ID: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    NEXT_ID.fetch_add(1, Ordering::Relaxed)
}

fn status_to_str(status: crate::sat::SolveStatus) -> &'static str {
    match status {
        crate::sat::SolveStatus::Unsat => "unsat",
        crate::sat::SolveStatus::Sat => "sat",
        crate::sat::SolveStatus::Unknown => "unknown",
    }
}

fn session_check_to_json(
    r: crate::smt2_parser::SessionCheckResult,
    produce_model: bool,
) -> Json {
    let mut m = BTreeMap::new();
    m.insert("status".to_string(), Json::Str(status_to_str(r.status).to_string()));
    m.insert("elapsed_ms".to_string(), Json::Float(r.elapsed_us as f64 / 1000.0));
    if let Some(reason) = r.reason {
        m.insert("reason".to_string(), Json::Str(reason));
    }
    if produce_model && r.status == crate::sat::SolveStatus::Sat {
        let mut model_map = BTreeMap::new();
        for (k, v) in r.model {
            match v {
                crate::smt2_parser::ModelVal::Bool(b) => {
                    model_map.insert(k, Json::Bool(b));
                }
                crate::smt2_parser::ModelVal::BvHex(hex) => {
                    model_map.insert(k, Json::Str(hex));
                }
            }
        }
        m.insert("model".to_string(), Json::Object(model_map));
    }
    Json::Object(m)
}

fn verdict_summary_json(label: &str, v: ConsensusVerdict) -> Result<Json, String> {
    let mut m = BTreeMap::new();
    m.insert("target".to_string(), Json::Str(label.to_string()));
    match v {
        ConsensusVerdict::AdmittedDualUnsat {
            smt2_sha256,
            pare_us,
            bitwuzla_us,
            ..
        } => {
            m.insert("status".to_string(), Json::Str("dual_unsat".to_string()));
            m.insert("smt2_sha256".to_string(), Json::Str(smt2_sha256));
            m.insert("pare_ms".to_string(), Json::Float(pare_us as f64 / 1000.0));
            m.insert("bitwuzla_ms".to_string(), Json::Float(bitwuzla_us as f64 / 1000.0));
        }
        ConsensusVerdict::AdmittedDratFallback {
            smt2_sha256,
            pare_us,
            bitwuzla_us,
            ..
        } => {
            m.insert("status".to_string(), Json::Str("drat_fallback".to_string()));
            m.insert("smt2_sha256".to_string(), Json::Str(smt2_sha256));
            m.insert("pare_ms".to_string(), Json::Float(pare_us as f64 / 1000.0));
            m.insert("bitwuzla_ms".to_string(), Json::Float(bitwuzla_us as f64 / 1000.0));
        }
        ConsensusVerdict::SoundnessAlarm { culprit, smt2, .. } => {
            return Err(format!(
                "SOUNDNESS ALARM on '{label}': culprit={culprit}\n{smt2}"
            ));
        }
        other => {
            return Err(format!("admission failed on '{label}': {other:?}"));
        }
    }
    Ok(Json::Object(m))
}

/// Run one-shot JSON mode: read entire stdin as one JSON request, write one JSON response.
pub fn run_oneshot(bitwuzla: Option<&BitwuzlaWorker>) -> Result<(), String> {
    let mut input = String::new();
    std::io::stdin()
        .read_to_string(&mut input)
        .map_err(|e| format!("failed reading stdin: {e}"))?;
    let resp = handle_request_json(&input, bitwuzla);
    println!("{resp}");
    Ok(())
}

use std::io::Read;

/// Run persistent NDJSON server mode: one JSON request per line, one JSON response per line.
pub fn run_serve(bitwuzla: Option<&BitwuzlaWorker>) -> Result<(), String> {
    let stdin = std::io::stdin();
    let mut stdout = std::io::stdout().lock();
    for line in stdin.lock().lines() {
        let line = line.map_err(|e| format!("failed reading stdin line: {e}"))?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let resp = handle_request_json(trimmed, bitwuzla);
        writeln!(stdout, "{resp}").map_err(|e| format!("failed writing stdout: {e}"))?;
        stdout.flush().map_err(|e| format!("failed flushing stdout: {e}"))?;
    }
    Ok(())
}

#[test]
fn long_json_strings_preserve_utf8_and_escape_special_bytes() {
    for tail in ["", "é", "\"", "\\", "\n", "\u{1f}"] {
        let input = format!("{}{tail}xyz", "A".repeat(1024));
        let encoded = Json::Str(input.clone()).to_json_string();
        assert_eq!(parse_json(&encoded).unwrap().as_str().unwrap(), input);
    }
}
