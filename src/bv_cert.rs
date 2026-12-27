//! Co-designed `EVIS-CERT-v1` canonical pure-`QF_BV` bit-blaster + certified `LRAT` solver.
//!
//! Implements the exact canonical bit-blasting specification in `docs/lrat_bv_cert_format.md`
//! so the standalone zero-trust micro-checker (`tools/evis_cert_check`) can independently
//! reconstruct base CNF clauses `1..=N_orig` directly from the original `EVBD` v1 slab and
//! check the binary `LRAT` refutation in linear time.

mod adders;
mod affine;
mod input_tree;
mod lanes;
mod parity;
mod products;

use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, HashMap};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

#[derive(Default)]
struct FxHasher(u64);
impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ (b as u64)).wrapping_mul(0x517cc1b727220a95);
        }
    }
    #[inline]
    fn write_i32(&mut self, i: i32) {
        self.0 = (self.0.rotate_left(5) ^ (i as u32 as u64)).wrapping_mul(0x517cc1b727220a95);
    }
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}
type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

use crate::bindag::{
    ARITY_EXT, FLAG_HAS_ARRAYS, FLAG_HAS_CRC32, FLAG_HAS_UF, HEADER_SIZE, MAGIC, MAX_OPCODE,
    NODE_SIZE, OP_AND, OP_BADD, OP_BAND, OP_BASHR, OP_BCOMP, OP_BLSHR, OP_BMUL, OP_BNAND, OP_BNEG,
    OP_BNOR, OP_BNOT, OP_BNUM, OP_BNUM_WIDE, OP_BOR, OP_BREDAND, OP_BREDOR, OP_BSDIV, OP_BSHL,
    OP_BSMOD, OP_BSREM, OP_BSUB, OP_BUDIV, OP_BUREM, OP_BXNOR, OP_BXOR, OP_CONCAT, OP_DISTINCT,
    OP_EQ, OP_EXTRACT, OP_EXT_ROTATE_LEFT, OP_EXT_ROTATE_RIGHT, OP_FALSE, OP_IMPLIES, OP_ITE,
    OP_NOT, OP_OR, OP_REPEAT, OP_ROTATE_LEFT, OP_ROTATE_RIGHT, OP_SELECT, OP_SGEQ, OP_SGT,
    OP_SIGN_EXT, OP_SLEQ, OP_SLT, OP_STORE, OP_SYM, OP_TRUE, OP_UF_APP, OP_UGEQ, OP_UGT, OP_ULEQ,
    OP_ULT, OP_XOR, OP_ZERO_EXT, SORT_ARRAY, SORT_BOOL, SORT_BV, VERSION, crc32,
};
use crate::bv::bits_to_hex_string;
use crate::lrat::{CertFinishError, LratState, bytes_to_hex, sha256_bytes};
use crate::sat::{Lit, ProveClauseOutcome, SatSolver, SolveStatus};
use crate::smt2_parser::{ModelVal, Smt2SolveResult};

const KNOWN_FLAGS_MASK: u16 = FLAG_HAS_ARRAYS | FLAG_HAS_UF | FLAG_HAS_CRC32;

/// Produced binary `EVIS-CERT-v1` certificate + metadata.
#[derive(Debug, Clone)]
pub struct CertArtifact {
    pub bytes: Vec<u8>,
    pub sha256_hex: String,
    pub num_vars: u32,
    pub num_orig_clauses: u64,
    pub num_steps: u64,
}

/// Certification status returned alongside `Smt2SolveResult` when `emit_cert=true`.
#[derive(Debug, Clone)]
pub enum CertOutcome {
    Certified(CertArtifact),
    Unsupported(String),
    BudgetExceeded(String),
    NotApplicable,
    Timeout,
}

/// Combined result of certified `EVBD` solving.
#[derive(Debug, Clone)]
pub struct CertifiedEvbdResult {
    pub solve: Smt2SolveResult,
    pub cert: CertOutcome,
}

#[inline]
fn read_u16(s: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([s[off], s[off + 1]])
}

#[inline]
fn read_u32(s: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([s[off], s[off + 1], s[off + 2], s[off + 3]])
}

#[inline]
fn read_u64(s: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        s[off],
        s[off + 1],
        s[off + 2],
        s[off + 3],
        s[off + 4],
        s[off + 5],
        s[off + 6],
        s[off + 7],
    ])
}

#[inline]
fn align4_checked(n: usize) -> Option<usize> {
    n.checked_add(3).map(|v| v & !3)
}

#[derive(Debug, Clone, Copy)]
struct CertNode {
    op: u8,
    sort_kind: u8,
    arity_raw: u8,
    width: u16,
    arg0: u32,
    arg1: u32,
}

struct PureBvEvbd<'a> {
    num_nodes: usize,
    nodes_sec: &'a [u8],
    args_sec: &'a [u8],
    const_sec: &'a [u8],
    roots: Vec<usize>,
    symbols: Vec<&'a str>,
}

impl<'a> PureBvEvbd<'a> {
    #[inline]
    fn node(&self, idx: usize) -> CertNode {
        let base = idx * NODE_SIZE;
        let op = self.nodes_sec[base];
        let fa = self.nodes_sec[base + 1];
        CertNode {
            op,
            sort_kind: fa >> 6,
            arity_raw: fa & 0x3F,
            width: read_u16(self.nodes_sec, base + 2),
            arg0: read_u32(self.nodes_sec, base + 4),
            arg1: read_u32(self.nodes_sec, base + 8),
        }
    }

    #[inline]
    fn fill_children(&self, n: CertNode, out: &mut Vec<usize>) {
        out.clear();
        if n.op <= OP_BNUM_WIDE {
            return;
        }
        if n.arity_raw >= 3 {
            let mut off = n.arg0 as usize;
            let count = if n.arity_raw == ARITY_EXT {
                let c = read_u32(self.args_sec, off * 4) as usize;
                off += 1;
                c
            } else {
                n.arity_raw as usize
            };
            for k in 0..count {
                out.push(read_u32(self.args_sec, (off + k) * 4) as usize);
            }
        } else if n.arity_raw == 1 {
            out.push(n.arg0 as usize);
        } else if n.arity_raw == 2 {
            out.push(n.arg0 as usize);
            out.push(n.arg1 as usize);
        }
    }
}

enum ParseCertEvbdErr {
    Malformed(String),
    Unsupported(String),
}

/// Strictly parse, validate, and typecheck an `EVBD` v1 slab for the pure `QF_BV` certified fragment.
fn parse_pure_bv_evbd<'a>(slab: &'a [u8]) -> Result<PureBvEvbd<'a>, ParseCertEvbdErr> {
    if slab.len() < HEADER_SIZE {
        return Err(ParseCertEvbdErr::Malformed(
            "EVBD slab shorter than 48-byte header".to_string(),
        ));
    }
    if &slab[0..4] != MAGIC {
        return Err(ParseCertEvbdErr::Malformed("bad EVBD magic".to_string()));
    }
    let version = read_u16(slab, 4);
    if version != VERSION {
        return Err(ParseCertEvbdErr::Malformed(format!(
            "unsupported EVBD version {version}"
        )));
    }
    let flags = read_u16(slab, 6);
    if (flags & !KNOWN_FLAGS_MASK) != 0 {
        return Err(ParseCertEvbdErr::Malformed(format!(
            "unsupported EVBD header flags {flags:#06x}"
        )));
    }
    let reserved = read_u64(slab, 40);
    if reserved != 0 {
        return Err(ParseCertEvbdErr::Malformed(format!(
            "non-zero EVBD reserved header field {reserved:#x}"
        )));
    }
    if (flags & (FLAG_HAS_ARRAYS | FLAG_HAS_UF)) != 0 {
        return Err(ParseCertEvbdErr::Unsupported(
            "EVBD header flags indicate arrays or UF outside certified QF_BV fragment".to_string(),
        ));
    }

    let num_nodes = read_u32(slab, 8) as usize;
    let num_args = read_u32(slab, 12) as usize;
    let num_symbols = read_u32(slab, 16) as usize;
    let num_roots = read_u32(slab, 20) as usize;
    let const_bytes = read_u32(slab, 24) as usize;
    let str_bytes = read_u32(slab, 28) as usize;
    let total_bytes = read_u32(slab, 32) as usize;
    let stored_crc = read_u32(slab, 36);

    if num_roots == 0 {
        return Err(ParseCertEvbdErr::Malformed(
            "EVBD slab must contain at least 1 root".to_string(),
        ));
    }

    let nodes_off = HEADER_SIZE;
    let nodes_len = num_nodes
        .checked_mul(NODE_SIZE)
        .ok_or_else(|| ParseCertEvbdErr::Malformed("EVBD nodes overflow".to_string()))?;
    let args_off = nodes_off
        .checked_add(nodes_len)
        .ok_or_else(|| ParseCertEvbdErr::Malformed("EVBD args offset overflow".to_string()))?;
    let args_len = num_args
        .checked_mul(4)
        .ok_or_else(|| ParseCertEvbdErr::Malformed("EVBD args overflow".to_string()))?;
    let roots_off = args_off
        .checked_add(args_len)
        .ok_or_else(|| ParseCertEvbdErr::Malformed("EVBD roots offset overflow".to_string()))?;
    let roots_len = num_roots
        .checked_mul(4)
        .ok_or_else(|| ParseCertEvbdErr::Malformed("EVBD roots overflow".to_string()))?;
    let syms_off = roots_off
        .checked_add(roots_len)
        .ok_or_else(|| ParseCertEvbdErr::Malformed("EVBD syms offset overflow".to_string()))?;
    let syms_len = num_symbols
        .checked_mul(8)
        .ok_or_else(|| ParseCertEvbdErr::Malformed("EVBD syms overflow".to_string()))?;
    let const_off = syms_off
        .checked_add(syms_len)
        .ok_or_else(|| ParseCertEvbdErr::Malformed("EVBD const offset overflow".to_string()))?;
    let const_padded = align4_checked(const_bytes)
        .ok_or_else(|| ParseCertEvbdErr::Malformed("EVBD const pad overflow".to_string()))?;
    let str_off = const_off
        .checked_add(const_padded)
        .ok_or_else(|| ParseCertEvbdErr::Malformed("EVBD str offset overflow".to_string()))?;
    let str_padded = align4_checked(str_bytes)
        .ok_or_else(|| ParseCertEvbdErr::Malformed("EVBD str pad overflow".to_string()))?;
    let expected_total = str_off
        .checked_add(str_padded)
        .ok_or_else(|| ParseCertEvbdErr::Malformed("EVBD total overflow".to_string()))?;

    if total_bytes != expected_total || slab.len() != total_bytes {
        return Err(ParseCertEvbdErr::Malformed(format!(
            "EVBD length mismatch: header={total_bytes}, expected={expected_total}, actual={}",
            slab.len()
        )));
    }
    if (flags & FLAG_HAS_CRC32) != 0 {
        let got = crc32(&slab[HEADER_SIZE..]);
        if got != stored_crc {
            return Err(ParseCertEvbdErr::Malformed(format!(
                "EVBD CRC32 mismatch: expected={stored_crc:#010x}, got={got:#010x}"
            )));
        }
    }

    let nodes_sec = &slab[nodes_off..args_off];
    let args_sec = &slab[args_off..roots_off];
    let roots_sec = &slab[roots_off..syms_off];
    let syms_sec = &slab[syms_off..const_off];
    let const_sec = &slab[const_off..const_off + const_bytes];
    let str_sec = &slab[str_off..str_off + str_bytes];

    let mut symbols = Vec::with_capacity(num_symbols);
    for s in 0..num_symbols {
        let off = read_u32(syms_sec, s * 8) as usize;
        let len = read_u32(syms_sec, s * 8 + 4) as usize;
        let end = off
            .checked_add(len)
            .ok_or_else(|| ParseCertEvbdErr::Malformed(format!("EVBD symbol {s} overflow")))?;
        if end > str_sec.len() {
            return Err(ParseCertEvbdErr::Malformed(format!(
                "EVBD symbol {s} out of bounds"
            )));
        }
        let name = std::str::from_utf8(&str_sec[off..end])
            .map_err(|_| ParseCertEvbdErr::Malformed(format!("EVBD symbol {s} invalid UTF-8")))?;
        symbols.push(name);
    }

    // Strict structural + sort/width typecheck across ALL nodes `0..num_nodes`.
    let mut node_sorts: Vec<(u8, u16)> = Vec::with_capacity(num_nodes);
    let mut sym_sorts: HashMap<u32, (u8, u16)> = HashMap::new();
    let mut cbuf: Vec<usize> = Vec::with_capacity(8);

    for i in 0..num_nodes {
        let base = i * NODE_SIZE;
        let op = nodes_sec[base];
        if op > MAX_OPCODE {
            return Err(ParseCertEvbdErr::Malformed(format!(
                "EVBD node {i}: unknown opcode {op}"
            )));
        }
        let fa = nodes_sec[base + 1];
        let sk = fa >> 6;
        let arity_raw = fa & 0x3F;
        let w = read_u16(nodes_sec, base + 2);
        let arg0 = read_u32(nodes_sec, base + 4);
        let arg1 = read_u32(nodes_sec, base + 8);

        if sk == SORT_ARRAY || matches!(op, OP_SELECT | OP_STORE | OP_UF_APP) {
            return Err(ParseCertEvbdErr::Unsupported(format!(
                "EVBD node {i} uses array/UF sort or op {op} outside certified QF_BV fragment"
            )));
        }
        match sk {
            SORT_BOOL => {
                if w != 1 {
                    return Err(ParseCertEvbdErr::Malformed(format!(
                        "EVBD node {i}: Bool must have width 1, got {w}"
                    )));
                }
            }
            SORT_BV => {
                if w == 0 {
                    return Err(ParseCertEvbdErr::Malformed(format!(
                        "EVBD node {i}: BitVec width must be >= 1"
                    )));
                }
            }
            _ => {
                return Err(ParseCertEvbdErr::Malformed(format!(
                    "EVBD node {i}: invalid sort_kind {sk}"
                )));
            }
        }

        if op <= OP_BNUM_WIDE {
            if arity_raw != 0 {
                return Err(ParseCertEvbdErr::Malformed(format!(
                    "EVBD node {i}: leaf op {op} must have arity 0"
                )));
            }
            match op {
                OP_TRUE | OP_FALSE => {
                    if sk != SORT_BOOL {
                        return Err(ParseCertEvbdErr::Malformed(format!(
                            "EVBD node {i}: Bool const has non-Bool sort"
                        )));
                    }
                }
                OP_SYM => {
                    if (arg0 as usize) >= num_symbols {
                        return Err(ParseCertEvbdErr::Malformed(format!(
                            "EVBD node {i}: symbol id {arg0} out of bounds"
                        )));
                    }
                    if let Some(&prev) = sym_sorts.get(&arg0) {
                        if prev != (sk, w) {
                            return Err(ParseCertEvbdErr::Malformed(format!(
                                "EVBD node {i}: conflicting sort for symbol '{}'",
                                symbols[arg0 as usize]
                            )));
                        }
                    } else {
                        sym_sorts.insert(arg0, (sk, w));
                    }
                }
                OP_BNUM => {
                    if sk != SORT_BV {
                        return Err(ParseCertEvbdErr::Malformed(format!(
                            "EVBD node {i}: OP_BNUM has non-BV sort"
                        )));
                    }
                }
                OP_BNUM_WIDE => {
                    if sk != SORT_BV {
                        return Err(ParseCertEvbdErr::Malformed(format!(
                            "EVBD node {i}: OP_BNUM_WIDE has non-BV sort"
                        )));
                    }
                    let off = arg0 as usize;
                    let len = arg1 as usize;
                    let max_bytes = (w as usize).div_ceil(8);
                    if len == 0 || len > max_bytes || off.checked_add(len).map_or(true, |e| e > const_sec.len()) {
                        return Err(ParseCertEvbdErr::Malformed(format!(
                            "EVBD node {i}: OP_BNUM_WIDE span invalid"
                        )));
                    }
                }
                _ => unreachable!(),
            }
        } else {
            cbuf.clear();
            if arity_raw >= 3 {
                let mut off = arg0 as usize;
                let count = if arity_raw == ARITY_EXT {
                    if off >= num_args {
                        return Err(ParseCertEvbdErr::Malformed(format!(
                            "EVBD node {i}: extended arity offset out of bounds"
                        )));
                    }
                    let c = read_u32(args_sec, off * 4) as usize;
                    off += 1;
                    c
                } else {
                    arity_raw as usize
                };
                if count == 0 || off.checked_add(count).map_or(true, |e| e > num_args) {
                    return Err(ParseCertEvbdErr::Malformed(format!(
                        "EVBD node {i}: invalid args slice"
                    )));
                }
                for k in 0..count {
                    let cid = read_u32(args_sec, (off + k) * 4) as usize;
                    if cid >= i {
                        return Err(ParseCertEvbdErr::Malformed(format!(
                            "EVBD node {i}: non-topological child {cid} >= {i}"
                        )));
                    }
                    cbuf.push(cid);
                }
            } else if arity_raw == 1 {
                let cid = arg0 as usize;
                if cid >= i {
                    return Err(ParseCertEvbdErr::Malformed(format!(
                        "EVBD node {i}: non-topological child {cid} >= {i}"
                    )));
                }
                cbuf.push(cid);
            } else if arity_raw == 2 {
                let c0 = arg0 as usize;
                let c1 = arg1 as usize;
                if c0 >= i || c1 >= i {
                    return Err(ParseCertEvbdErr::Malformed(format!(
                        "EVBD node {i}: non-topological children ({c0}, {c1}) >= {i}"
                    )));
                }
                cbuf.push(c0);
                cbuf.push(c1);
            } else {
                return Err(ParseCertEvbdErr::Malformed(format!(
                    "EVBD node {i}: non-leaf op {op} has arity 0"
                )));
            }

            typecheck_node(i, op, sk, w, arg1, &cbuf, &node_sorts)
                .map_err(ParseCertEvbdErr::Malformed)?;
        }

        node_sorts.push((sk, w));
    }

    let mut roots = Vec::with_capacity(num_roots);
    for r in 0..num_roots {
        let rid = read_u32(roots_sec, r * 4) as usize;
        if rid >= num_nodes {
            return Err(ParseCertEvbdErr::Malformed(format!(
                "EVBD root {r} id {rid} out of bounds"
            )));
        }
        if node_sorts[rid].0 != SORT_BOOL {
            return Err(ParseCertEvbdErr::Malformed(format!(
                "EVBD root {r} (node {rid}) is not Bool"
            )));
        }
        roots.push(rid);
    }

    Ok(PureBvEvbd {
        num_nodes,
        nodes_sec,
        args_sec,
        const_sec,
        roots,
        symbols,
    })
}

fn typecheck_node(
    idx: usize,
    op: u8,
    sk: u8,
    w: u16,
    param: u32,
    children: &[usize],
    sorts: &[(u8, u16)],
) -> Result<(), String> {
    let cs = |k: usize| sorts[children[k]];
    let err = |msg: &str| Err(format!("EVBD node {idx} (op {op}): {msg}"));
    match op {
        OP_NOT => {
            if children.len() != 1 || sk != SORT_BOOL || cs(0).0 != SORT_BOOL {
                return err("OP_NOT requires 1 Bool child and Bool sort");
            }
        }
        OP_AND | OP_OR => {
            if children.is_empty() || sk != SORT_BOOL || children.iter().any(|&c| sorts[c].0 != SORT_BOOL) {
                return err("OP_AND/OP_OR requires >=1 Bool children and Bool sort");
            }
        }
        OP_XOR | OP_IMPLIES => {
            if children.len() < 2 || sk != SORT_BOOL || children.iter().any(|&c| sorts[c].0 != SORT_BOOL) {
                return err("OP_XOR/OP_IMPLIES requires >=2 Bool children and Bool sort");
            }
        }
        OP_EQ | OP_DISTINCT => {
            if children.len() < 2 || sk != SORT_BOOL {
                return err("OP_EQ/OP_DISTINCT requires >=2 children and Bool sort");
            }
            let first = cs(0);
            if children[1..].iter().any(|&c| sorts[c] != first) {
                return err("OP_EQ/OP_DISTINCT children must have identical sort & width");
            }
        }
        OP_ITE => {
            if children.len() != 3 || cs(0).0 != SORT_BOOL || cs(1) != (sk, w) || cs(2) != (sk, w) {
                return err("OP_ITE requires (Bool, T, T) -> T");
            }
        }
        OP_BNEG | OP_BNOT | OP_ROTATE_LEFT | OP_ROTATE_RIGHT => {
            if children.len() != 1 || sk != SORT_BV || cs(0) != (SORT_BV, w) {
                return err("unary BV op requires 1 BV(w) child matching node width");
            }
        }
        OP_BADD | OP_BSUB | OP_BMUL | OP_BAND | OP_BOR | OP_BXOR => {
            if children.is_empty() || sk != SORT_BV || children.iter().any(|&c| sorts[c] != (SORT_BV, w)) {
                return err("n-ary BV op requires >=1 BV(w) children matching node width");
            }
        }
        OP_BUDIV | OP_BUREM | OP_BSDIV | OP_BSREM | OP_BSMOD | OP_BNAND | OP_BNOR | OP_BXNOR
        | OP_BSHL | OP_BLSHR | OP_BASHR | OP_EXT_ROTATE_LEFT | OP_EXT_ROTATE_RIGHT => {
            if children.len() != 2 || sk != SORT_BV || cs(0) != (SORT_BV, w) || cs(1) != (SORT_BV, w) {
                return err("binary BV op requires 2 BV(w) children matching node width");
            }
        }
        OP_BCOMP => {
            if children.len() != 2 || sk != SORT_BV || w != 1 || cs(0).0 != SORT_BV || cs(0) != cs(1) {
                return err("OP_BCOMP requires 2 equal-width BV children and BV(1) sort");
            }
        }
        OP_BREDOR | OP_BREDAND => {
            if children.len() != 1 || sk != SORT_BV || w != 1 || cs(0).0 != SORT_BV {
                return err("OP_BREDOR/OP_BREDAND requires 1 BV child and BV(1) sort");
            }
        }
        OP_ULT | OP_ULEQ | OP_UGT | OP_UGEQ | OP_SLT | OP_SLEQ | OP_SGT | OP_SGEQ => {
            if children.len() != 2 || sk != SORT_BOOL || cs(0).0 != SORT_BV || cs(0) != cs(1) {
                return err("BV comparison requires 2 equal-width BV children and Bool sort");
            }
        }
        OP_CONCAT => {
            if children.len() < 2 || sk != SORT_BV {
                return err("OP_CONCAT requires >=2 BV children and BV sort");
            }
            let mut sum = 0usize;
            for &c in children {
                if sorts[c].0 != SORT_BV {
                    return err("OP_CONCAT child is not BV");
                }
                sum = sum.saturating_add(sorts[c].1 as usize);
            }
            if sum != w as usize {
                return err("OP_CONCAT child width sum mismatch");
            }
        }
        OP_EXTRACT => {
            if children.len() != 1 || sk != SORT_BV || cs(0).0 != SORT_BV {
                return err("OP_EXTRACT requires 1 BV child and BV sort");
            }
            let hi = (param >> 16) as usize;
            let lo = (param & 0xFFFF) as usize;
            let cw = cs(0).1 as usize;
            if hi < lo || hi >= cw || hi - lo + 1 != w as usize {
                return err("OP_EXTRACT bounds mismatch");
            }
        }
        OP_ZERO_EXT | OP_SIGN_EXT => {
            if children.len() != 1 || sk != SORT_BV || cs(0).0 != SORT_BV {
                return err("extend requires 1 BV child and BV sort");
            }
            if (cs(0).1 as usize).checked_add(param as usize) != Some(w as usize) {
                return err("extend width mismatch");
            }
        }
        OP_REPEAT => {
            if children.len() != 1 || sk != SORT_BV || cs(0).0 != SORT_BV || param == 0 {
                return err("OP_REPEAT requires 1 BV child and count >= 1");
            }
            if (cs(0).1 as usize).checked_mul(param as usize) != Some(w as usize) {
                return err("OP_REPEAT width mismatch");
            }
        }
        _ => return err("unexpected opcode"),
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Canonical 3-Valued Wire Bit-Blaster (`docs/lrat_bv_cert_format.md` §3)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Wire {
    Const(bool),
    /// 1-based DIMACS literal (`+v` or `-v`, `lit != 0`).
    Lit(i32),
}

impl Wire {
    #[inline]
    fn not(self) -> Self {
        match self {
            Wire::Const(b) => Wire::Const(!b),
            Wire::Lit(l) => Wire::Lit(-l),
        }
    }
}

#[derive(Debug, Clone)]
enum Val {
    Bool(Wire),
    Bv(Vec<Wire>),
}

impl Val {
    fn as_bool(&self) -> Wire {
        match *self {
            Val::Bool(w) => w,
            Val::Bv(_) => unreachable!("typechecked Bool"),
        }
    }

    fn as_bv(&self) -> &[Wire] {
        match self {
            Val::Bv(v) => v,
            Val::Bool(_) => unreachable!("typechecked BV"),
        }
    }
}

#[derive(Debug, Clone)]
enum SymWires {
    Bool(Option<i32>), // None if symbol was dead (not allocated)
    Bv(Vec<Option<i32>>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum GateDef {
    Input,
    And(i32, i32),
    Xor(i32, i32),
    Ite(i32, i32, i32),
}

impl GateDef {
    fn clause_count(self) -> u64 {
        match self {
            Self::Input => 0,
            Self::And(..) => 3,
            Self::Xor(..) => 4,
            Self::Ite(..) => 6,
        }
    }

    /// Original Tseitin clauses, in exactly the order used by evis-cert-check.
    fn emit(self, z: i32, mut emit: impl FnMut(&[i32])) {
        match self {
            Self::Input => {}
            Self::And(x, y) => {
                emit(&[-z, x]);
                emit(&[-z, y]);
                emit(&[z, -x, -y]);
            }
            Self::Xor(x, y) => {
                emit(&[-z, -x, -y]);
                emit(&[-z, x, y]);
                emit(&[z, -x, y]);
                emit(&[z, x, -y]);
            }
            Self::Ite(c, t, e) => {
                emit(&[-c, -t, z]);
                emit(&[-c, t, -z]);
                emit(&[c, -e, z]);
                emit(&[c, e, -z]);
                emit(&[-t, -e, z]);
                emit(&[t, e, -z]);
            }
        }
    }
}

struct CanonicalCnf {
    num_vars: u32,
    /// First original clause ID for each 1-based gate. Root units follow the gates.
    first_cid: Vec<u64>,
    num_clauses: u64,
    sym_wires: Vec<(String, SymWires)>,
    /// Shift-overflow indicator variables (0-based) for zero-TCB root failed-literal probing.
    probe_vars: Vec<usize>,
    /// 1-indexed gate definitions (`gates[v]` for `v in 1..=num_vars`) for 256-bit sim + FRAIG.
    gates: Vec<GateDef>,
    /// 1-based root assertion literals (for active COI filtering in Certified FRAIG).
    root_lits: Vec<i32>,
    /// 1-based clause ID if an asserted root already evaluated to `Wire::Const(false)`.
    empty_orig_cid: Option<u64>,
}

impl CanonicalCnf {
    /// Decompose a disequality into XOR outputs and the ANDs joining their
    /// negations. A repeated gate is propagated only once. Check polarity
    /// on every edge, even if its variable has already been seen.
    fn xor_miter(&self, root: i32) -> Option<(Vec<usize>, Vec<usize>)> {
        let mut pending = vec![-root];
        let mut joins = Vec::new();
        let mut outputs = Vec::new();
        let mut seen = vec![false; self.gates.len()];
        while let Some(lit) = pending.pop() {
            let v = lit.unsigned_abs() as usize;
            match self.gates[v] {
                GateDef::And(a, b) if lit > 0 => {
                    if !seen[v] {
                        pending.extend([a, b]);
                        joins.push(v);
                    }
                }
                GateDef::Xor(..) if lit < 0 => {
                    if !seen[v] {
                        outputs.push(v);
                    }
                }
                _ => return None,
            }
            seen[v] = true;
        }
        joins.sort_unstable();
        Some((outputs, joins))
    }

    /// Try one RUP step before building watch lists. A positive AND forces both
    /// inputs, and those literals may in turn imply a forbidden conjunction.
    fn root_conflict(&self) -> Option<Vec<u64>> {
        if let Some(id) = self.empty_orig_cid {
            return Some(vec![id]);
        }
        let mut values = vec![0i32; self.gates.len()];
        // Record each propagation once. Slice out unrelated conjuncts by
        // walking the two conflicting assignments back to their root units.
        let mut trail = Vec::new();
        let trace = |trail: Vec<(usize, u64, usize, usize)>, conflict: usize| {
            let mut needed = vec![false; self.gates.len()];
            needed[conflict] = true;
            let mut hints = Vec::new();
            for (v, id, a, b) in trail.into_iter().rev() {
                if needed[v] {
                    hints.push(id);
                    needed[a] = true;
                    needed[b] = true;
                }
            }
            hints.reverse();
            Some(hints)
        };
        let mut stack = Vec::new();
        let root_id = self.num_clauses - self.root_lits.len() as u64 + 1;
        for (i, &lit) in self.root_lits.iter().enumerate() {
            stack.push((lit, root_id + i as u64, 0));
        }
        while let Some((lit, id, parent)) = stack.pop() {
            let v = lit.unsigned_abs() as usize;
            if values[v] == lit {
                continue;
            }
            trail.push((v, id, parent, 0));
            if values[v] == -lit {
                return trace(trail, v);
            }
            values[v] = lit;
            if lit > 0 && let GateDef::And(x, y) = self.gates[v] {
                stack.push((x, self.first_cid[v], v));
                stack.push((y, self.first_cid[v] + 1, v));
            }
        }
        for (v, &gate) in self.gates.iter().enumerate().skip(1) {
            if let GateDef::And(x, y) = gate
                && values[v] <= 0
                && values[x.unsigned_abs() as usize] == x
                && values[y.unsigned_abs() as usize] == y
            {
                trail.push((v, self.first_cid[v] + 2, x.unsigned_abs() as usize, y.unsigned_abs() as usize));
                if values[v] < 0 {
                    return trace(trail, v);
                }
                values[v] = v as i32;
            }
        }
        None
    }

    fn materialize(&self) -> Clauses {
        let n = self.num_clauses as usize;
        let mut clauses = Clauses {
            lit_pool: Vec::with_capacity(3 * n),
            clause_offsets: Vec::with_capacity(n + 1),
        };
        clauses.clause_offsets.push(0);
        for (v, &gate) in self.gates.iter().enumerate().skip(1) {
            debug_assert_eq!(clauses.clause_offsets.len() as u64, self.first_cid[v]);
            gate.emit(v as i32, |cl| clauses.emit_clause(cl));
        }
        for &lit in &self.root_lits {
            clauses.emit_clause(&[lit]);
        }
        debug_assert_eq!(clauses.clause_offsets.len(), n + 1);
        clauses
    }
}

struct Clauses {
    lit_pool: Vec<Lit>,
    clause_offsets: Vec<usize>,
}

impl Clauses {
    #[inline]
    fn emit_clause(&mut self, lits: &[i32]) {
        for &l in lits {
            self.lit_pool.push(dimacs_to_sat_lit(l));
        }
        self.clause_offsets.push(self.lit_pool.len());
    }

    #[inline]
    fn clause(&self, idx: usize) -> &[Lit] {
        let s = self.clause_offsets[idx];
        let e = self.clause_offsets[idx + 1];
        &self.lit_pool[s..e]
    }
}

#[derive(Clone)]
struct CanonicalBitBlaster {
    num_vars: u32,
    first_cid: Vec<u64>,
    num_clauses: u64,
    and_cache: FxMap<(i32, i32), i32>,
    xor_cache: FxMap<(i32, i32), i32>,
    ite_cache: FxMap<(i32, i32, i32), i32>,
    probe_vars: Vec<usize>,
    gates: Vec<GateDef>,
}

#[inline]
fn dimacs_to_sat_lit(l: i32) -> Lit {
    debug_assert_ne!(l, 0);
    let v = (l.unsigned_abs() - 1) as usize;
    if l > 0 {
        Lit::pos(v)
    } else {
        Lit::neg_var(v)
    }
}

impl CanonicalBitBlaster {
    fn new() -> Self {
        Self {
            num_vars: 0,
            first_cid: vec![0],
            num_clauses: 0,
            and_cache: FxMap::default(),
            xor_cache: FxMap::default(),
            ite_cache: FxMap::default(),
            probe_vars: Vec::new(),
            gates: vec![GateDef::Input], // index 0 unused (1-based var IDs)
        }
    }

    #[inline]
    fn next_var_with(&mut self, def: GateDef) -> i32 {
        self.num_vars = self.num_vars.checked_add(1).expect("SAT var overflow");
        self.gates.push(def);
        self.first_cid.push(self.num_clauses + 1);
        self.num_clauses += def.clause_count();
        self.num_vars as i32
    }

    #[inline]
    fn next_var(&mut self) -> i32 {
        self.next_var_with(GateDef::Input)
    }

    fn mk_and(&mut self, a: Wire, b: Wire) -> Wire {
        match (a, b) {
            (Wire::Const(false), _) | (_, Wire::Const(false)) => Wire::Const(false),
            (Wire::Const(true), x) | (x, Wire::Const(true)) => x,
            (Wire::Lit(la), Wire::Lit(lb)) => {
                if la == lb {
                    return Wire::Lit(la);
                }
                if la == -lb {
                    return Wire::Const(false);
                }
                let key = if la < lb { (la, lb) } else { (lb, la) };
                let z = match self.and_cache.entry(key) {
                    Entry::Occupied(slot) => *slot.get(),
                    Entry::Vacant(slot) => {
                        slot.insert(self.gates.len() as i32);
                        self.next_var_with(GateDef::And(key.0, key.1))
                    }
                };
                Wire::Lit(z)
            }
        }
    }

    #[inline]
    fn mk_or(&mut self, a: Wire, b: Wire) -> Wire {
        self.mk_and(a.not(), b.not()).not()
    }

    fn mk_xor(&mut self, a: Wire, b: Wire) -> Wire {
        match (a, b) {
            (Wire::Const(false), x) | (x, Wire::Const(false)) => x,
            (Wire::Const(true), x) | (x, Wire::Const(true)) => x.not(),
            (Wire::Lit(la), Wire::Lit(lb)) => {
                if la == lb {
                    return Wire::Const(false);
                }
                if la == -lb {
                    return Wire::Const(true);
                }
                let flip = (la < 0) ^ (lb < 0);
                let va = la.abs();
                let vb = lb.abs();
                let key = if va < vb { (va, vb) } else { (vb, va) };
                let z = match self.xor_cache.entry(key) {
                    Entry::Occupied(slot) => *slot.get(),
                    Entry::Vacant(slot) => {
                        slot.insert(self.gates.len() as i32);
                        self.next_var_with(GateDef::Xor(key.0, key.1))
                    }
                };
                Wire::Lit(if flip { -z } else { z })
            }
        }
    }

    fn mk_ite(&mut self, c: Wire, t: Wire, e: Wire) -> Wire {
        if c == Wire::Const(true) {
            return t;
        }
        if c == Wire::Const(false) {
            return e;
        }
        if t == e {
            return t;
        }
        if t == Wire::Const(true) {
            return self.mk_or(c, e);
        }
        if t == Wire::Const(false) {
            return self.mk_and(c.not(), e);
        }
        if e == Wire::Const(false) {
            return self.mk_and(c, t);
        }
        if e == Wire::Const(true) {
            return self.mk_or(c.not(), t);
        }
        if t == e.not() {
            return self.mk_xor(c, e);
        }
        if c == t {
            return self.mk_or(c, e);
        }
        if c == t.not() {
            return self.mk_and(c.not(), e);
        }
        if c == e {
            return self.mk_and(c, t);
        }
        if c == e.not() {
            return self.mk_or(c.not(), t);
        }

        let (Wire::Lit(lc), Wire::Lit(lt), Wire::Lit(le)) = (c, t, e) else {
            unreachable!()
        };
        let (c_pos, t1, e1) = if lc < 0 { (-lc, le, lt) } else { (lc, lt, le) };
        let (flip, t_norm, e_norm) = if t1 < 0 {
            (true, -t1, -e1)
        } else {
            (false, t1, e1)
        };
        let key = (c_pos, t_norm, e_norm);
        let z = match self.ite_cache.entry(key) {
            Entry::Occupied(slot) => *slot.get(),
            Entry::Vacant(slot) => {
                slot.insert(self.gates.len() as i32);
                self.next_var_with(GateDef::Ite(c_pos, t_norm, e_norm))
            }
        };
        Wire::Lit(if flip { -z } else { z })
    }

    fn val_eq(&mut self, a: &Val, b: &Val) -> Wire {
        match (a, b) {
            (Val::Bool(wa), Val::Bool(wb)) => self.mk_xor(*wa, *wb).not(),
            (Val::Bv(ba), Val::Bv(bb)) => self.bv_eq(ba, bb),
            _ => unreachable!(),
        }
    }

    fn bv_eq(&mut self, a: &[Wire], b: &[Wire]) -> Wire {
        let mut eq = Wire::Const(true);
        for k in 0..a.len() {
            let bit_eq = self.mk_xor(a[k], b[k]).not();
            eq = self.mk_and(eq, bit_eq);
        }
        eq
    }

    fn bv_ite(&mut self, c: Wire, t: &[Wire], e: &[Wire]) -> Vec<Wire> {
        let mut out = Vec::with_capacity(t.len());
        for k in 0..t.len() {
            out.push(self.mk_ite(c, t[k], e[k]));
        }
        out
    }

    fn add_carry(&mut self, a: &[Wire], b: &[Wire], mut cin: Wire) -> (Vec<Wire>, Wire) {
        let w = a.len();
        let mut sum = Vec::with_capacity(w);
        for k in 0..w {
            let ab = self.mk_xor(a[k], b[k]);
            let s = self.mk_xor(ab, cin);
            let c1 = self.mk_and(a[k], b[k]);
            let c2 = self.mk_and(ab, cin);
            cin = self.mk_or(c1, c2);
            sum.push(s);
        }
        (sum, cin)
    }

    fn sub_borrow(&mut self, a: &[Wire], b: &[Wire]) -> (Vec<Wire>, Wire) {
        let nb: Vec<Wire> = b.iter().map(|&x| x.not()).collect();
        self.add_carry(a, &nb, Wire::Const(true))
    }

    fn bv_neg(&mut self, a: &[Wire]) -> Vec<Wire> {
        let na: Vec<Wire> = a.iter().map(|&x| x.not()).collect();
        let zeros = vec![Wire::Const(false); a.len()];
        self.add_carry(&na, &zeros, Wire::Const(true)).0
    }

    fn bv_mul(&mut self, a: &[Wire], b: &[Wire]) -> Vec<Wire> {
        let w = a.len();
        let mut acc = vec![Wire::Const(false); w];
        for j in 0..w {
            if b[j] == Wire::Const(false) {
                continue;
            }
            let mut pp = vec![Wire::Const(false); w];
            for i in 0..(w - j) {
                pp[i + j] = self.mk_and(a[i], b[j]);
            }
            acc = self.add_carry(&acc, &pp, Wire::Const(false)).0;
        }
        acc
    }

    fn bv_udiv_urem(&mut self, a: &[Wire], b: &[Wire]) -> (Vec<Wire>, Vec<Wire>) {
        let w = a.len();
        let mut rem = vec![Wire::Const(false); w + 1];
        let mut b_ext = Vec::with_capacity(w + 1);
        b_ext.extend_from_slice(b);
        b_ext.push(Wire::Const(false));
        let mut q_raw = vec![Wire::Const(false); w];

        for i in (0..w).rev() {
            let mut rem_next = Vec::with_capacity(w + 1);
            rem_next.push(a[i]);
            rem_next.extend_from_slice(&rem[..w]);
            let (diff, ge) = self.sub_borrow(&rem_next, &b_ext);
            q_raw[i] = ge;
            rem = self.bv_ite(ge, &diff, &rem_next);
        }
        let r_raw = rem[..w].to_vec();
        let zeros = vec![Wire::Const(false); w];
        let ones = vec![Wire::Const(true); w];
        let b_zero = self.bv_eq(b, &zeros);
        let q = self.bv_ite(b_zero, &ones, &q_raw);
        let r = self.bv_ite(b_zero, a, &r_raw);
        (q, r)
    }

    fn bv_sdiv_srem(&mut self, a: &[Wire], b: &[Wire]) -> (Vec<Wire>, Vec<Wire>) {
        let w = a.len();
        let sign_a = a[w - 1];
        let sign_b = b[w - 1];
        let neg_a = self.bv_neg(a);
        let neg_b = self.bv_neg(b);
        let abs_a = self.bv_ite(sign_a, &neg_a, a);
        let abs_b = self.bv_ite(sign_b, &neg_b, b);
        let (uq, ur) = self.bv_udiv_urem(&abs_a, &abs_b);
        let q_neg_cond = self.mk_xor(sign_a, sign_b);
        let neg_uq = self.bv_neg(&uq);
        let sq = self.bv_ite(q_neg_cond, &neg_uq, &uq);
        let neg_ur = self.bv_neg(&ur);
        let sr = self.bv_ite(sign_a, &neg_ur, &ur);
        (sq, sr)
    }

    fn bv_smod(&mut self, a: &[Wire], b: &[Wire]) -> Vec<Wire> {
        let w = a.len();
        let sign_a = a[w - 1];
        let sign_b = b[w - 1];
        let neg_a = self.bv_neg(a);
        let neg_b = self.bv_neg(b);
        let abs_a = self.bv_ite(sign_a, &neg_a, a);
        let abs_b = self.bv_ite(sign_b, &neg_b, b);
        let (_, u) = self.bv_udiv_urem(&abs_a, &abs_b);
        let zeros = vec![Wire::Const(false); w];
        let u_zero = self.bv_eq(&u, &zeros);
        let neg_u = self.bv_neg(&u);
        let c10 = self.add_carry(&neg_u, b, Wire::Const(false)).0;
        let c01 = self.add_carry(&u, b, Wire::Const(false)).0;
        let b_pos = self.bv_ite(sign_a, &c10, &u);
        let b_neg = self.bv_ite(sign_a, &neg_u, &c01);
        let raw = self.bv_ite(sign_b, &b_neg, &b_pos);
        self.bv_ite(u_zero, &zeros, &raw)
    }

    fn shift_overflow(&mut self, b: &[Wire], w: usize, k: usize) -> Wire {
        let mut hi_or = Wire::Const(false);
        for &bit in &b[k..w] {
            hi_or = self.mk_or(hi_or, bit);
        }
        if (1usize << k) == w {
            hi_or
        } else {
            let w_const = const_bv_wires(w as u64, k);
            let low_ge = self.sub_borrow(&b[..k], &w_const).1;
            self.mk_or(hi_or, low_ge)
        }
    }

    fn bv_shift(&mut self, a: &[Wire], b: &[Wire], kind: u8) -> Vec<Wire> {
        let w = a.len();
        let k = ceil_log2(w);
        let fill = if kind == OP_BASHR {
            a[w - 1]
        } else {
            Wire::Const(false)
        };
        let ovf = self.shift_overflow(b, w, k);
        if let Wire::Lit(l) = ovf {
            if self.probe_vars.len() < 32 {
                self.probe_vars.push((l.unsigned_abs() - 1) as usize);
            }
        }
        let mut cur = a.to_vec();
        for s in 0..k {
            let dist = 1usize << s;
            let sel = b[s];
            let mut next = Vec::with_capacity(w);
            for i in 0..w {
                let shifted = if kind == OP_BSHL {
                    if i >= dist { cur[i - dist] } else { fill }
                } else if i + dist < w {
                    cur[i + dist]
                } else {
                    fill
                };
                next.push(self.mk_ite(sel, shifted, cur[i]));
            }
            cur = next;
        }
        let mut out = Vec::with_capacity(w);
        for i in 0..w {
            out.push(self.mk_ite(ovf, fill, cur[i]));
        }
        out
    }

    fn bv_ext_rotate(&mut self, a: &[Wire], b: &[Wire], left: bool) -> Vec<Wire> {
        let w = a.len();
        if w <= 1 {
            return a.to_vec();
        }
        let rot = if w.is_power_of_two() {
            b.to_vec()
        } else {
            let w_const = const_bv_wires(w as u64, w);
            self.bv_udiv_urem(b, &w_const).1
        };
        let k = ceil_log2(w);
        let mut cur = a.to_vec();
        for s in 0..k {
            let dist = (1usize << s) % w;
            let sel = rot[s];
            let mut next = Vec::with_capacity(w);
            for i in 0..w {
                let src = if left {
                    (i + w - dist) % w
                } else {
                    (i + dist) % w
                };
                next.push(self.mk_ite(sel, cur[src], cur[i]));
            }
            cur = next;
        }
        cur
    }
}

#[inline]
fn ceil_log2(w: usize) -> usize {
    let mut k = 0usize;
    while (1usize << k) < w {
        k += 1;
    }
    k
}

fn const_bv_wires(val: u64, w: usize) -> Vec<Wire> {
    let mut bits = Vec::with_capacity(w);
    for k in 0..w {
        let bit = k < 64 && ((val >> k) & 1) != 0;
        bits.push(Wire::Const(bit));
    }
    bits
}

fn flip_msb(bits: &[Wire]) -> Vec<Wire> {
    let mut v = bits.to_vec();
    let last = v.len() - 1;
    v[last] = v[last].not();
    v
}

/// One bounded checkpoint per binary server. Only deterministic bit-blasting
/// state is reused. Each request still validates and hashes the full slab,
/// computes liveness from its own roots, and starts with an empty proof.
pub(crate) struct BlastPrefix {
    nodes: Vec<u8>,
    args: Vec<u8>,
    constants: Vec<u8>,
    live: Vec<bool>,
    bb: CanonicalBitBlaster,
    vals: Vec<Option<Val>>,
    order: Vec<u32>,
    wires: HashMap<u32, SymWires>,
}

impl BlastPrefix {
    fn capture(
        dag: &PureBvEvbd<'_>,
        live: &[bool],
        end: usize,
        bb: &CanonicalBitBlaster,
    ) -> Option<Self> {
        let mut args_end = 0;
        let mut bits = 0u64;
        for j in 0..end {
            let n = dag.node(j);
            bits += u64::from(n.width);
            if n.op > OP_BNUM_WIDE && n.arity_raw >= 3 {
                let offset = n.arg0 as usize;
                let words = if n.arity_raw == ARITY_EXT {
                    1 + read_u32(dag.args_sec, offset * 4) as usize
                } else {
                    n.arity_raw as usize
                };
                args_end = args_end.max((offset + words) * 4);
            }
        }
        if bits > 256 * 1024 {
            return None;
        }
        Some(Self {
            nodes: dag.nodes_sec[..end * NODE_SIZE].to_vec(),
            args: dag.args_sec[..args_end].to_vec(),
            constants: dag.const_sec.to_vec(),
            live: live[..end].to_vec(),
            bb: bb.clone(),
            vals: Vec::new(),
            order: Vec::new(),
            wires: HashMap::new(),
        })
    }

    fn matches(&self, dag: &PureBvEvbd<'_>, live: &[bool], end: usize) -> bool {
        // Prefix operands are topologically earlier. Equality of the node
        // bytes also fixes the offsets and arities of indirect argument lists.
        self.nodes == dag.nodes_sec[..end * NODE_SIZE]
            && self.live == live[..end]
            && dag.args_sec.starts_with(&self.args)
            && self.constants == dag.const_sec
    }
}

fn bitblast_pure_bv_evbd(
    dag: &PureBvEvbd<'_>,
    deadline: Option<Instant>,
    cache: Option<&mut Option<BlastPrefix>>,
) -> Result<Option<CanonicalCnf>, String> {
    // 1. Deterministic backward COI liveness from roots.
    let mut live = vec![false; dag.num_nodes];
    for &r in &dag.roots {
        live[r] = true;
    }
    let mut children = Vec::with_capacity(8);
    let mut mux_bits = 0usize;
    let mut xor_bits = 0usize;
    for i in (0..dag.num_nodes).rev() {
        if !live[i] {
            continue;
        }
        let n = dag.node(i);
        match n.op {
            OP_ITE => mux_bits = mux_bits.saturating_add(usize::from(n.width)),
            OP_BXOR => xor_bits = xor_bits.saturating_add(usize::from(n.width)),
            _ => {}
        }
        dag.fill_children(n, &mut children);
        for &c in &children {
            live[c] = true;
        }
    }

    // 2. Forward canonical bit-blasting in node order `0..num_nodes`.
    // Consecutive obligations often change only a short conclusion. Leave
    // the tail out of the checkpoint. No symbol may be introduced or revived
    // there, so names need only be looked up in the current slab at the end.
    let end = dag.num_nodes.saturating_sub(32) / 32 * 32;
    let mut cache = cache.filter(|_| {
        (4096..=32768).contains(&dag.num_nodes)
            && mux_bits >= 4096
            && dag.args_sec.len() <= 1 << 20
            && dag.const_sec.len() <= 1 << 20
            && (end..dag.num_nodes).all(|i| dag.node(i).op != OP_SYM)
    });
    let mut checkpoint = cache
        .as_mut()
        .and_then(|slot| slot.take())
        .filter(|p| p.matches(dag, &live, end));
    let mut sym_vals: HashMap<u32, Val> = HashMap::new();
    let (mut bb, mut vals, mut sym_order, mut sym_wires_map, start) =
        if let Some(p) = checkpoint.as_mut() {
            (
                p.bb.clone(),
                std::mem::take(&mut p.vals),
                std::mem::take(&mut p.order),
                std::mem::take(&mut p.wires),
                end,
            )
        } else {
            let mut bb = CanonicalBitBlaster::new();
            // Cap speculative storage since constant propagation can discard
            // most of a wide operation.
            bb.ite_cache.reserve(mux_bits.min(48 * 1024));
            bb.xor_cache.reserve(xor_bits.min(48 * 1024));
            let capacity = mux_bits.saturating_add(xor_bits).min(64 * 1024);
            bb.gates.reserve(capacity);
            bb.first_cid.reserve(capacity);
            (bb, Vec::new(), Vec::new(), HashMap::new(), 0)
        };
    vals.resize(dag.num_nodes, None);
    for i in start..dag.num_nodes {
        if i == end && cache.is_some() && checkpoint.is_none() && bb.num_vars <= 65_536 {
            checkpoint = BlastPrefix::capture(dag, &live, end, &bb);
        }
        if i == start || (i & 255) == 0 {
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    return Ok(None);
                }
            }
        }
        let n = dag.node(i);
        if !live[i] {
            if n.op == OP_SYM && !sym_wires_map.contains_key(&n.arg0) {
                sym_order.push(n.arg0);
                let sw = if n.sort_kind == SORT_BOOL {
                    SymWires::Bool(None)
                } else {
                    SymWires::Bv(vec![None; n.width as usize])
                };
                sym_wires_map.insert(n.arg0, sw);
            }
            continue;
        }

        let val = match n.op {
            OP_TRUE => Val::Bool(Wire::Const(true)),
            OP_FALSE => Val::Bool(Wire::Const(false)),
            OP_SYM => {
                if let Some(existing) = sym_vals.get(&n.arg0) {
                    existing.clone()
                } else {
                    if !sym_wires_map.contains_key(&n.arg0) {
                        sym_order.push(n.arg0);
                    }
                    let (v, sw) = if n.sort_kind == SORT_BOOL {
                        let var = bb.next_var();
                        (Val::Bool(Wire::Lit(var)), SymWires::Bool(Some(var)))
                    } else {
                        let w = n.width as usize;
                        let mut bits = Vec::with_capacity(w);
                        let mut wvars = Vec::with_capacity(w);
                        for _ in 0..w {
                            let var = bb.next_var();
                            bits.push(Wire::Lit(var));
                            wvars.push(Some(var));
                        }
                        (Val::Bv(bits), SymWires::Bv(wvars))
                    };
                    sym_wires_map.insert(n.arg0, sw);
                    sym_vals.insert(n.arg0, v.clone());
                    v
                }
            }
            OP_BNUM => {
                let v = (n.arg0 as u64) | ((n.arg1 as u64) << 32);
                Val::Bv(const_bv_wires(v, n.width as usize))
            }
            OP_BNUM_WIDE => {
                let off = n.arg0 as usize;
                let len = n.arg1 as usize;
                let bytes = &dag.const_sec[off..off + len];
                let w = n.width as usize;
                let mut bits = Vec::with_capacity(w);
                for k in 0..w {
                    let bi = k >> 3;
                    let bit = bi < bytes.len() && ((bytes[bi] >> (k & 7)) & 1) != 0;
                    bits.push(Wire::Const(bit));
                }
                Val::Bv(bits)
            }
            _ => {
                dag.fill_children(n, &mut children);
                let get = |k: usize| vals[children[k]].as_ref().unwrap();
                match n.op {
                    OP_NOT => Val::Bool(get(0).as_bool().not()),
                    OP_AND => {
                        let mut acc = get(0).as_bool();
                        for k in 1..children.len() {
                            acc = bb.mk_and(acc, get(k).as_bool());
                        }
                        Val::Bool(acc)
                    }
                    OP_OR => {
                        let mut acc = get(0).as_bool();
                        for k in 1..children.len() {
                            acc = bb.mk_or(acc, get(k).as_bool());
                        }
                        Val::Bool(acc)
                    }
                    OP_XOR => {
                        let mut acc = get(0).as_bool();
                        for k in 1..children.len() {
                            acc = bb.mk_xor(acc, get(k).as_bool());
                        }
                        Val::Bool(acc)
                    }
                    OP_IMPLIES => {
                        let mut acc = get(children.len() - 1).as_bool();
                        for k in (0..children.len() - 1).rev() {
                            acc = bb.mk_or(get(k).as_bool().not(), acc);
                        }
                        Val::Bool(acc)
                    }
                    OP_EQ => {
                        let mut acc = Wire::Const(true);
                        for k in 0..(children.len() - 1) {
                            let eq = bb.val_eq(get(k), get(k + 1));
                            acc = bb.mk_and(acc, eq);
                        }
                        Val::Bool(acc)
                    }
                    OP_DISTINCT => {
                        let mut acc = Wire::Const(true);
                        for a in 0..children.len() {
                            for b in (a + 1)..children.len() {
                                let ne = bb.val_eq(get(a), get(b)).not();
                                acc = bb.mk_and(acc, ne);
                            }
                        }
                        Val::Bool(acc)
                    }
                    OP_ITE => {
                        let cond = get(0).as_bool();
                        match (get(1), get(2)) {
                            (Val::Bool(t), Val::Bool(e)) => Val::Bool(bb.mk_ite(cond, *t, *e)),
                            (Val::Bv(t), Val::Bv(e)) => Val::Bv(bb.bv_ite(cond, t, e)),
                            _ => unreachable!(),
                        }
                    }
                    OP_BNEG => Val::Bv(bb.bv_neg(get(0).as_bv())),
                    OP_BNOT => Val::Bv(get(0).as_bv().iter().map(|&w| w.not()).collect()),
                    OP_BADD => {
                        let mut acc = get(0).as_bv().to_vec();
                        for k in 1..children.len() {
                            acc = bb.add_carry(&acc, get(k).as_bv(), Wire::Const(false)).0;
                        }
                        Val::Bv(acc)
                    }
                    OP_BSUB => {
                        let mut acc = get(0).as_bv().to_vec();
                        for k in 1..children.len() {
                            acc = bb.sub_borrow(&acc, get(k).as_bv()).0;
                        }
                        Val::Bv(acc)
                    }
                    OP_BMUL => {
                        let mut acc = get(0).as_bv().to_vec();
                        for k in 1..children.len() {
                            acc = bb.bv_mul(&acc, get(k).as_bv());
                        }
                        Val::Bv(acc)
                    }
                    OP_BUDIV => Val::Bv(bb.bv_udiv_urem(get(0).as_bv(), get(1).as_bv()).0),
                    OP_BUREM => Val::Bv(bb.bv_udiv_urem(get(0).as_bv(), get(1).as_bv()).1),
                    OP_BSDIV => Val::Bv(bb.bv_sdiv_srem(get(0).as_bv(), get(1).as_bv()).0),
                    OP_BSREM => Val::Bv(bb.bv_sdiv_srem(get(0).as_bv(), get(1).as_bv()).1),
                    OP_BSMOD => Val::Bv(bb.bv_smod(get(0).as_bv(), get(1).as_bv())),
                    OP_BAND => {
                        let mut acc = get(0).as_bv().to_vec();
                        for k in 1..children.len() {
                            let rhs = get(k).as_bv();
                            for bit in 0..acc.len() {
                                acc[bit] = bb.mk_and(acc[bit], rhs[bit]);
                            }
                        }
                        Val::Bv(acc)
                    }
                    OP_BOR => {
                        let mut acc = get(0).as_bv().to_vec();
                        for k in 1..children.len() {
                            let rhs = get(k).as_bv();
                            for bit in 0..acc.len() {
                                acc[bit] = bb.mk_or(acc[bit], rhs[bit]);
                            }
                        }
                        Val::Bv(acc)
                    }
                    OP_BXOR => {
                        let mut acc = get(0).as_bv().to_vec();
                        for k in 1..children.len() {
                            let rhs = get(k).as_bv();
                            for bit in 0..acc.len() {
                                acc[bit] = bb.mk_xor(acc[bit], rhs[bit]);
                            }
                        }
                        Val::Bv(acc)
                    }
                    OP_BNAND => {
                        let a = get(0).as_bv();
                        let b = get(1).as_bv();
                        Val::Bv((0..a.len()).map(|k| bb.mk_and(a[k], b[k]).not()).collect())
                    }
                    OP_BNOR => {
                        let a = get(0).as_bv();
                        let b = get(1).as_bv();
                        Val::Bv((0..a.len()).map(|k| bb.mk_or(a[k], b[k]).not()).collect())
                    }
                    OP_BXNOR => {
                        let a = get(0).as_bv();
                        let b = get(1).as_bv();
                        Val::Bv((0..a.len()).map(|k| bb.mk_xor(a[k], b[k]).not()).collect())
                    }
                    OP_BCOMP => Val::Bv(vec![bb.bv_eq(get(0).as_bv(), get(1).as_bv())]),
                    OP_BSHL | OP_BLSHR | OP_BASHR => {
                        Val::Bv(bb.bv_shift(get(0).as_bv(), get(1).as_bv(), n.op))
                    }
                    OP_ULT => Val::Bool(bb.sub_borrow(get(0).as_bv(), get(1).as_bv()).1.not()),
                    OP_ULEQ => Val::Bool(bb.sub_borrow(get(1).as_bv(), get(0).as_bv()).1),
                    OP_UGT => Val::Bool(bb.sub_borrow(get(1).as_bv(), get(0).as_bv()).1.not()),
                    OP_UGEQ => Val::Bool(bb.sub_borrow(get(0).as_bv(), get(1).as_bv()).1),
                    OP_SLT => {
                        let a = flip_msb(get(0).as_bv());
                        let b = flip_msb(get(1).as_bv());
                        Val::Bool(bb.sub_borrow(&a, &b).1.not())
                    }
                    OP_SLEQ => {
                        let a = flip_msb(get(0).as_bv());
                        let b = flip_msb(get(1).as_bv());
                        Val::Bool(bb.sub_borrow(&b, &a).1)
                    }
                    OP_SGT => {
                        let a = flip_msb(get(0).as_bv());
                        let b = flip_msb(get(1).as_bv());
                        Val::Bool(bb.sub_borrow(&b, &a).1.not())
                    }
                    OP_SGEQ => {
                        let a = flip_msb(get(0).as_bv());
                        let b = flip_msb(get(1).as_bv());
                        Val::Bool(bb.sub_borrow(&a, &b).1)
                    }
                    OP_CONCAT => {
                        let mut bits = Vec::with_capacity(n.width as usize);
                        for k in (0..children.len()).rev() {
                            bits.extend_from_slice(get(k).as_bv());
                        }
                        Val::Bv(bits)
                    }
                    OP_EXTRACT => {
                        let hi = (n.arg1 >> 16) as usize;
                        let lo = (n.arg1 & 0xFFFF) as usize;
                        Val::Bv(get(0).as_bv()[lo..=hi].to_vec())
                    }
                    OP_ZERO_EXT => {
                        let mut bits = Vec::with_capacity(n.width as usize);
                        bits.extend_from_slice(get(0).as_bv());
                        bits.resize(n.width as usize, Wire::Const(false));
                        Val::Bv(bits)
                    }
                    OP_SIGN_EXT => {
                        let src = get(0).as_bv();
                        let sign = *src.last().unwrap();
                        let mut bits = Vec::with_capacity(n.width as usize);
                        bits.extend_from_slice(src);
                        bits.resize(n.width as usize, sign);
                        Val::Bv(bits)
                    }
                    OP_ROTATE_LEFT => {
                        let src = get(0).as_bv();
                        let w = src.len();
                        let r = (n.arg1 as usize) % w;
                        Val::Bv((0..w).map(|k| src[(k + w - r) % w]).collect())
                    }
                    OP_ROTATE_RIGHT => {
                        let src = get(0).as_bv();
                        let w = src.len();
                        let r = (n.arg1 as usize) % w;
                        Val::Bv((0..w).map(|k| src[(k + r) % w]).collect())
                    }
                    OP_REPEAT => {
                        let src = get(0).as_bv();
                        let count = n.arg1 as usize;
                        let mut bits = Vec::with_capacity(src.len() * count);
                        for _ in 0..count {
                            bits.extend_from_slice(src);
                        }
                        Val::Bv(bits)
                    }
                    OP_BREDOR => {
                        let mut acc = Wire::Const(false);
                        for &bit in get(0).as_bv() {
                            acc = bb.mk_or(acc, bit);
                        }
                        Val::Bv(vec![acc])
                    }
                    OP_BREDAND => {
                        let mut acc = Wire::Const(true);
                        for &bit in get(0).as_bv() {
                            acc = bb.mk_and(acc, bit);
                        }
                        Val::Bv(vec![acc])
                    }
                    OP_EXT_ROTATE_LEFT => {
                        Val::Bv(bb.bv_ext_rotate(get(0).as_bv(), get(1).as_bv(), true))
                    }
                    OP_EXT_ROTATE_RIGHT => {
                        Val::Bv(bb.bv_ext_rotate(get(0).as_bv(), get(1).as_bv(), false))
                    }
                    _ => unreachable!(),
                }
            }
        };
        vals[i] = Some(val);
    }

    // 3. Emit root assertions in exact order.
    let mut root_lits = Vec::with_capacity(dag.roots.len());
    let mut empty_orig_cid = None;
    for &rid in &dag.roots {
        match vals[rid].as_ref().unwrap().as_bool() {
            Wire::Const(true) => {}
            Wire::Const(false) => {
                bb.num_clauses += 1;
                if empty_orig_cid.is_none() {
                    empty_orig_cid = Some(bb.num_clauses);
                }
            }
            Wire::Lit(l) => {
                bb.num_clauses += 1;
                root_lits.push(l);
            }
        }
    }

    if let (Some(slot), Some(mut p)) = (cache, checkpoint) {
        vals.truncate(end);
        p.vals = vals;
        p.order = sym_order.clone();
        p.wires = sym_wires_map.clone();
        *slot = Some(p);
    }
    let sym_wires = sym_order
        .into_iter()
        .map(|sid| {
            let name = dag.symbols[sid as usize].to_string();
            let sw = sym_wires_map.remove(&sid).unwrap();
            (name, sw)
        })
        .collect();

    Ok(Some(CanonicalCnf {
        num_vars: bb.num_vars,
        first_cid: bb.first_cid,
        num_clauses: bb.num_clauses,
        sym_wires,
        probe_vars: bb.probe_vars,
        gates: bb.gates,
        root_lits,
        empty_orig_cid,
    }))
}

fn extract_certified_model(
    sat: &SatSolver,
    sym_wires: &[(String, SymWires)],
) -> BTreeMap<String, ModelVal> {
    let mut model = BTreeMap::new();
    for (name, sw) in sym_wires {
        match sw {
            SymWires::Bool(opt_var) => {
                let v = opt_var.map_or(false, |v1| sat.model_value((v1 - 1) as usize));
                model.insert(name.clone(), ModelVal::Bool(v));
            }
            SymWires::Bv(vars) => {
                let bits: Vec<bool> = vars
                    .iter()
                    .map(|opt| opt.map_or(false, |v1| sat.model_value((v1 - 1) as usize)))
                    .collect();
                model.insert(name.clone(), ModelVal::BvHex(bits_to_hex_string(&bits)));
            }
        }
    }
    model
}

/// Solve an `EVBD` v1 slab in certified `EVIS-CERT-v1` mode.
///
/// - For pure `QF_BV` slabs within `cert_max_bytes`: bit-blasts canonically, solves with
///   native binary `LRAT` logging, and returns `CertOutcome::Certified(artifact)` on `UNSAT`
///   (or exact verified model + `CertOutcome::NotApplicable` on `SAT`).
/// - For non-certified slabs (Arrays / UF): delegates transparently to the standard solver
///   and returns `CertOutcome::Unsupported(reason)` (NEVER emits a bogus certificate).
pub fn solve_evbd_certified(
    slab: &[u8],
    timeout_ms: u64,
    produce_model: bool,
    enable_fraig_fallback: bool,
    emit_cuts_fallback: bool,
    max_threads_fallback: usize,
    cut_opts_fallback: crate::smt2_parser::CutPlanOptions,
    cert_max_bytes: usize,
) -> Result<CertifiedEvbdResult, String> {
    solve_evbd_certified_cached(
        slab, timeout_ms, produce_model, enable_fraig_fallback, emit_cuts_fallback,
        max_threads_fallback, cut_opts_fallback, cert_max_bytes, None,
    )
}

pub(crate) fn solve_evbd_certified_cached(
    slab: &[u8],
    timeout_ms: u64,
    produce_model: bool,
    enable_fraig_fallback: bool,
    emit_cuts_fallback: bool,
    max_threads_fallback: usize,
    cut_opts_fallback: crate::smt2_parser::CutPlanOptions,
    cert_max_bytes: usize,
    cache: Option<&mut Option<BlastPrefix>>,
) -> Result<CertifiedEvbdResult, String> {
    let t0 = Instant::now();
    let deadline = if timeout_ms > 0 {
        Some(t0 + Duration::from_millis(timeout_ms))
    } else {
        None
    };

    let dag = match parse_pure_bv_evbd(slab) {
        Ok(d) => d,
        Err(ParseCertEvbdErr::Malformed(e)) => return Err(e),
        Err(ParseCertEvbdErr::Unsupported(reason)) => {
            // Fall back to standard solver for solving, cleanly reporting cert unsupported.
            let solve = crate::bindag::solve_evbd_with_options(
                slab,
                timeout_ms,
                produce_model,
                enable_fraig_fallback,
                emit_cuts_fallback,
                max_threads_fallback,
                cut_opts_fallback,
            )?;
            return Ok(CertifiedEvbdResult {
                solve,
                cert: CertOutcome::Unsupported(reason),
            });
        }
    };

    let evbd_sha256 = sha256_bytes(slab);
    let Some(cnf) = bitblast_pure_bv_evbd(&dag, deadline, cache)? else {
        return Ok(CertifiedEvbdResult {
            solve: Smt2SolveResult {
                status: SolveStatus::Unknown,
                elapsed_us: t0.elapsed().as_micros(),
                model: BTreeMap::new(),
                fraig_merges: 0,
                fraig_const_merges: 0,
                fraig_sat_checks: 0,
                aig_nodes: 0,
                dead_defs_sliced: 0,
                cuts: Vec::new(),
                cut_plan: Vec::new(),
                cut_plan_capped: false,
                reason: Some("timeout during canonical EVBD bit-blasting".to_string()),
            },
            cert: CertOutcome::Timeout,
        });
    };

    let num_orig = cnf.num_clauses;

    let direct = if let Some(hints) = cnf.root_conflict() {
        let mut lrat = LratState::new(cnf.num_vars as usize, num_orig, cert_max_bytes);
        lrat.log_add(&[], &hints);
        Some(lrat)
    } else {
        parity::prove(&cnf, cert_max_bytes, deadline)
            .or_else(|| adders::prove(&cnf, cert_max_bytes, deadline))
            .or_else(|| lanes::prove(&cnf, cert_max_bytes, deadline))
            .or_else(|| input_tree::prove_shift(&cnf, cert_max_bytes, deadline))
    };
    if let Some(lrat) = direct {
        let nv = lrat.num_vars;
        let no = lrat.num_orig_clauses;
        let cert = match lrat.into_direct_cert(evbd_sha256) {
            Ok(bytes) => {
                let sha256_hex = bytes_to_hex(&sha256_bytes(&bytes));
                let trimmed_steps = u64::from_le_bytes(bytes[24..32].try_into().unwrap());
                CertOutcome::Certified(CertArtifact {
                    bytes,
                    sha256_hex,
                    num_vars: nv,
                    num_orig_clauses: no,
                    num_steps: trimmed_steps,
                })
            }
            Err(CertFinishError::BudgetExceeded { max_bytes }) => CertOutcome::BudgetExceeded(
                format!("LRAT certificate exceeded cert_max_bytes={max_bytes}"),
            ),
            Err(CertFinishError::IncompleteProof(msg)) => {
                return Err(format!("internal LRAT certification error: {msg}"));
            }
        };
        return Ok(CertifiedEvbdResult {
            solve: Smt2SolveResult {
                status: SolveStatus::Unsat,
                elapsed_us: t0.elapsed().as_micros(),
                model: BTreeMap::new(),
                fraig_merges: 0,
                fraig_const_merges: 0,
                fraig_sat_checks: 0,
                aig_nodes: cnf.num_vars as usize,
                dead_defs_sliced: 0,
                cuts: Vec::new(),
                cut_plan: Vec::new(),
                cut_plan_capped: false,
                reason: None,
            },
            cert,
        });
    }

    let clauses = cnf.materialize();
    let mut sat = SatSolver::with_capacity(cnf.num_vars as usize, num_orig as usize);
    sat.reserve_vars(cnf.num_vars as usize);
    sat.enable_lrat(num_orig, cert_max_bytes);

    let mut load_ok = true;
    for idx in 0..(num_orig as usize) {
        if !sat.add_orig_clause_lrat((idx as u64) + 1, clauses.clause(idx)) {
            load_ok = false;
            break;
        }
    }

    let mut tree_proof = None;
    let mut fraig_stats = CertifiedFraigStats::default();
    let status = if !load_ok {
        SolveStatus::Unsat
    } else {
        // 1. Optional zero-TCB root failed-literal probing on shift-overflow indicators for
        //    single-symbol queries (collapses dead upper shift bits at level 0 immediately).
        let live_input_bits: usize = cnf
            .sym_wires
            .iter()
            .map(|(_, sw)| match sw {
                SymWires::Bool(Some(_)) => 1,
                SymWires::Bv(vs) => vs.iter().filter(|v| v.is_some()).count(),
                _ => 0,
            })
            .sum();
        let probe_ok = if !cnf.probe_vars.is_empty()
            && cnf.sym_wires.len() == 1
            && live_input_bits <= 256
        {
            sat.probe_failed_vars(&cnf.probe_vars)
        } else {
            true
        };
        if !probe_ok {
            SolveStatus::Unsat
        } else {
            let mut protected = vec![false; cnf.num_vars as usize];
            for (_, sw) in &cnf.sym_wires {
                match sw {
                    SymWires::Bool(Some(v1)) => protected[(*v1 - 1) as usize] = true,
                    SymWires::Bv(vs) => {
                        for v1 in vs.iter().flatten() {
                            protected[(*v1 - 1) as usize] = true;
                        }
                    }
                    _ => {}
                }
            }
            sat.set_protected_vars(&protected);

            let small_inputs = collect_unassigned_inputs(&sat, &cnf.sym_wires, 12);
            if let Some(ref small) = small_inputs {
                // A complete input tree has at most 256 leaves here. Larger
                // input sets keep the existing budgeted FRAIG sweep.
                let mut result = SolveStatus::Unknown;
                if cnf.num_vars >= 4_000 {
                    if small.len() <= 8 {
                        tree_proof = input_tree::prove(&mut sat, &cnf, small, deadline);
                        if tree_proof.is_some() {
                            result = SolveStatus::Unsat;
                        }
                    } else {
                        result = run_certified_fraig(
                            &mut sat, &cnf, false, true, deadline, &mut fraig_stats,
                        );
                    }
                }
                if result != SolveStatus::Unknown {
                    result
                } else {
                    // MSB-first branching on tiny <=12-bit input cubes collapses half the circuit
                    // at every upper decision level (5x-10x faster & smaller LRAT proofs on CRC/shift).
                    sat.prioritize_small_inputs(small);
                    sat.solve_with_assumptions_deadline(&[], None, deadline)
                }
            } else {
                // Give CDCL a short chance to use any lifted XOR relations
                // before probing individual equivalences with FRAIG.
                let lifted = parity::lift_muxes(&mut sat, &cnf, deadline);
                let sprint_dl = match deadline {
                    Some(dl) => Some(dl.min(Instant::now() + Duration::from_millis(8))),
                    None => Some(Instant::now() + Duration::from_millis(8)),
                };
                let sprint = match lifted {
                    Err(()) => SolveStatus::Unsat,
                    Ok(count) => {
                        let conflicts = if count == 0 { 250 } else { 512 };
                        sat.solve_with_assumptions_deadline(&[], Some(conflicts), sprint_dl)
                    }
                };
                if sprint != SolveStatus::Unknown {
                    sprint
                } else {
                    // 3. Hard multi-input miter -> Bottom-up 256-bit Simulation + Pure-RUP
                    //    Certified FRAIG sweep (+0 TCB rules!) with adaptive early exit.
                    let fraig_res =
                        run_certified_fraig(&mut sat, &cnf, false, false, deadline, &mut fraig_stats);
                    if fraig_res != SolveStatus::Unknown {
                        fraig_res
                    } else {
                        // 4. Certified Preprocessing Pipeline (+0 new checker rules!):
                        //    ELS (Tarjan SCC binary-equivalence substitution) -> Structural Gate
                        //    Congruence Closure -> ELS -> Subsumption/SSR -> BVE -> Vivification.
                        let mut pre_unsat = false;
                        let mut pre_sat = false;
                        for round in 0..2usize {
                            let (ok_e, els_cnt) = sat.els_lrat(&protected, deadline);
                            if !ok_e {
                                pre_unsat = true;
                                break;
                            }
                            if round == 0 || els_cnt > 0 {
                                let (cc_status, cc_merges) = certified_congruence_closure(
                                    &mut sat,
                                    &cnf,
                                    deadline,
                                    &mut fraig_stats,
                                );
                                match cc_status {
                                    SolveStatus::Unsat => {
                                        pre_unsat = true;
                                        break;
                                    }
                                    SolveStatus::Sat => {
                                        pre_sat = true;
                                        break;
                                    }
                                    SolveStatus::Unknown => {}
                                }
                                if cc_merges > 0 {
                                    let (ok_e2, _) = sat.els_lrat(&protected, deadline);
                                    if !ok_e2 {
                                        pre_unsat = true;
                                        break;
                                    }
                                }
                            }
                            if !sat.subsume_and_strengthen_lrat(200_000, deadline) {
                                pre_unsat = true;
                                break;
                            }
                            if !sat.bve_lrat(&protected, 8_192, deadline) {
                                pre_unsat = true;
                                break;
                            }
                        }
                        if pre_unsat {
                            SolveStatus::Unsat
                        } else if pre_sat {
                            SolveStatus::Sat
                        } else if !sat.subsume_and_strengthen_lrat(100_000, deadline) {
                            SolveStatus::Unsat
                        } else if !sat.vivify_lrat(512, true, deadline) {
                            SolveStatus::Unsat
                        } else {
                            products::schedule(&mut sat, &dag, &cnf, deadline).unwrap_or_else(|| {
                                solve_cdcl_portfolio_in_place(&mut sat, max_threads_fallback, deadline)
                            })
                        }
                    }
                }
            }
        }
    };

    match status {
        SolveStatus::Unsat => {
            let lrat = tree_proof.unwrap_or_else(|| sat.take_lrat().expect("LRAT enabled"));
            let nv = lrat.num_vars;
            let no = lrat.num_orig_clauses;
            let cert = match lrat.into_cert(evbd_sha256) {
                Ok(bytes) => {
                    let sha256_hex = bytes_to_hex(&sha256_bytes(&bytes));
                    let trimmed_steps = u64::from_le_bytes(bytes[24..32].try_into().unwrap());
                    CertOutcome::Certified(CertArtifact {
                        bytes,
                        sha256_hex,
                        num_vars: nv,
                        num_orig_clauses: no,
                        num_steps: trimmed_steps,
                    })
                }
                Err(CertFinishError::BudgetExceeded { max_bytes }) => CertOutcome::BudgetExceeded(
                    format!("LRAT certificate exceeded cert_max_bytes={max_bytes}"),
                ),
                Err(CertFinishError::IncompleteProof(msg)) => {
                    return Err(format!("internal LRAT certification error: {msg}"));
                }
            };
            Ok(CertifiedEvbdResult {
                solve: Smt2SolveResult {
                    status: SolveStatus::Unsat,
                    elapsed_us: t0.elapsed().as_micros(),
                    model: BTreeMap::new(),
                    fraig_merges: fraig_stats.merges,
                    fraig_const_merges: fraig_stats.const_merges,
                    fraig_sat_checks: fraig_stats.sat_checks,
                    aig_nodes: cnf.num_vars as usize,
                    dead_defs_sliced: 0,
                    cuts: Vec::new(),
                    cut_plan: Vec::new(),
                    cut_plan_capped: false,
                    reason: None,
                },
                cert,
            })
        }
        SolveStatus::Sat => {
            debug_assert!(sat.verify_model(), "certified SAT model verification failed");
            let model = if produce_model {
                extract_certified_model(&sat, &cnf.sym_wires)
            } else {
                BTreeMap::new()
            };
            Ok(CertifiedEvbdResult {
                solve: Smt2SolveResult {
                    status: SolveStatus::Sat,
                    elapsed_us: t0.elapsed().as_micros(),
                    model,
                    fraig_merges: fraig_stats.merges,
                    fraig_const_merges: fraig_stats.const_merges,
                    fraig_sat_checks: fraig_stats.sat_checks,
                    aig_nodes: cnf.num_vars as usize,
                    dead_defs_sliced: 0,
                    cuts: Vec::new(),
                    cut_plan: Vec::new(),
                    cut_plan_capped: false,
                    reason: None,
                },
                cert: CertOutcome::NotApplicable,
            })
        }
        SolveStatus::Unknown => Ok(CertifiedEvbdResult {
            solve: Smt2SolveResult {
                status: SolveStatus::Unknown,
                elapsed_us: t0.elapsed().as_micros(),
                model: BTreeMap::new(),
                fraig_merges: fraig_stats.merges,
                fraig_const_merges: fraig_stats.const_merges,
                fraig_sat_checks: fraig_stats.sat_checks,
                aig_nodes: cnf.num_vars as usize,
                dead_defs_sliced: 0,
                cuts: Vec::new(),
                cut_plan: Vec::new(),
                cut_plan_capped: false,
                reason: Some("timeout".to_string()),
            },
            cert: CertOutcome::Timeout,
        }),
    }
}

fn solve_cdcl_portfolio_in_place(
    sat: &mut SatSolver,
    max_threads: usize,
    deadline: Option<Instant>,
) -> SolveStatus {
    let n_workers = if max_threads == 0 {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .min(4)
    } else {
        max_threads.min(4)
    };
    if n_workers <= 1 {
        return sat.solve_with_assumptions_deadline(&[], None, deadline);
    }

    let stop = Arc::new(AtomicBool::new(false));
    let base = std::mem::replace(sat, SatSolver::new());
    let mut workers: Vec<SatSolver> = Vec::with_capacity(n_workers);
    for wid in 1..n_workers {
        let mut w = base.clone();
        w.set_stop_flag(Some(Arc::clone(&stop)));
        w.configure_portfolio_worker(wid);
        workers.push(w);
    }
    let mut w0 = base;
    w0.set_stop_flag(Some(Arc::clone(&stop)));
    w0.configure_portfolio_worker(0);
    workers.insert(0, w0);

    let winner: Mutex<Option<(SatSolver, SolveStatus)>> = Mutex::new(None);
    std::thread::scope(|s| {
        for mut w in workers {
            let stop_ref = &stop;
            let win_ref = &winner;
            s.spawn(move || {
                let st = w.solve_with_assumptions_deadline(&[], None, deadline);
                if st != SolveStatus::Unknown {
                    stop_ref.store(true, Ordering::Relaxed);
                    let mut guard = win_ref.lock().unwrap();
                    if guard.is_none() {
                        *guard = Some((w, st));
                    }
                }
            });
        }
    });

    if let Some((mut win_sat, st)) = winner.into_inner().unwrap() {
        win_sat.set_stop_flag(None);
        *sat = win_sat;
        st
    } else {
        SolveStatus::Unknown
    }
}

// ---------------------------------------------------------------------------
// Bottom-Up 256-Bit Simulation + Pure-RUP Certified FRAIG (`+0` TCB Growth!)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, Default)]
struct CertifiedFraigStats {
    merges: usize,
    const_merges: usize,
    sat_checks: usize,
}

#[inline]
fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn collect_unassigned_inputs(
    sat: &SatSolver,
    sym_wires: &[(String, SymWires)],
    max_cap: usize,
) -> Option<Vec<usize>> {
    let mut out = Vec::new();
    for (_, sw) in sym_wires {
        match sw {
            SymWires::Bool(Some(v1)) => {
                let v = (*v1 - 1) as usize;
                if sat.is_unassigned(v) {
                    out.push(v);
                    if out.len() > max_cap {
                        return None;
                    }
                }
            }
            SymWires::Bv(vars) => {
                for opt in vars {
                    if let Some(v1) = opt {
                        let v = (*v1 - 1) as usize;
                        if sat.is_unassigned(v) {
                            out.push(v);
                            if out.len() > max_cap {
                                return None;
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    if out.is_empty() { None } else { Some(out) }
}

#[inline]
fn eval_sim_lit(sim: &[[u64; 4]], lit: i32) -> [u64; 4] {
    let s = sim[lit.unsigned_abs() as usize];
    if lit < 0 {
        [!s[0], !s[1], !s[2], !s[3]]
    } else {
        s
    }
}

#[inline]
fn normalize_sig(s: [u64; 4]) -> ([u64; 4], bool) {
    if (s[0] & 1) != 0 {
        ([!s[0], !s[1], !s[2], !s[3]], true)
    } else {
        (s, false)
    }
}

fn simulate_gates_256(sat: &SatSolver, cnf: &CanonicalCnf) -> Vec<[u64; 4]> {
    let n = cnf.num_vars as usize;
    let mut sim = vec![[0u64; 4]; n + 1];

    // Check if total unassigned primary inputs <= 8 -> exact exhaustive 256-lane truth table!
    let small_inputs = collect_unassigned_inputs(sat, &cnf.sym_wires, 8);
    let mut small_bit_idx: FxMap<usize, usize> = FxMap::default();
    if let Some(ref si) = small_inputs {
        for (bit_k, &v0) in si.iter().enumerate() {
            small_bit_idx.insert(v0 + 1, bit_k);
        }
    }

    // Also map each primary input var to its bit-position inside its symbol (for structured word 0).
    let mut sym_bit_pos: Vec<u16> = vec![u16::MAX; n + 1];
    for (_, sw) in &cnf.sym_wires {
        match sw {
            SymWires::Bool(Some(v1)) => sym_bit_pos[*v1 as usize] = 0,
            SymWires::Bv(vars) => {
                for (bit_i, opt) in vars.iter().enumerate() {
                    if let Some(v1) = opt {
                        sym_bit_pos[*v1 as usize] = (bit_i & 0xFFFF) as u16;
                    }
                }
            }
            _ => {}
        }
    }

    let mut rng = 0xD1B5_4A32_D192_ED03u64;
    for v in 1..=n {
        let lvl0 = sat.lit_val(Lit::pos(v - 1));
        if lvl0 == 1 {
            sim[v] = [!0u64; 4];
            continue;
        }
        if lvl0 == -1 {
            sim[v] = [0u64; 4];
            continue;
        }

        sim[v] = match cnf.gates[v] {
            GateDef::Input => {
                if let Some(&bit_k) = small_bit_idx.get(&v) {
                    // Exact exhaustive 256-lane truth table across lanes 0..255!
                    let mut w = [0u64; 4];
                    for lane in 0..256usize {
                        if ((lane >> bit_k) & 1) != 0 {
                            w[lane >> 6] |= 1u64 << (lane & 63);
                        }
                    }
                    w
                } else {
                    // Word 0 (lanes 0..63): low 6 bits = exact 0..63, upper bits = 0 (hits small shifts/indices!).
                    // Word 1 (lanes 64..127): low 8 bits = random 0..255, upper bits = 0 (hits 256-bit shifts!).
                    // Words 2..3 (lanes 128..255): full-width SplitMix64 random across all bits.
                    let bp = sym_bit_pos[v] as usize;
                    let w0 = if bp < 6 {
                        let mut pat = 0u64;
                        for lane in 0..64usize {
                            if ((lane >> bp) & 1) != 0 {
                                pat |= 1u64 << lane;
                            }
                        }
                        pat
                    } else {
                        0u64
                    };
                    let w1 = if bp < 8 { splitmix64(&mut rng) } else { 0u64 };
                    [w0, w1, splitmix64(&mut rng), splitmix64(&mut rng)]
                }
            }
            GateDef::And(x, y) => {
                let sx = eval_sim_lit(&sim, x);
                let sy = eval_sim_lit(&sim, y);
                [sx[0] & sy[0], sx[1] & sy[1], sx[2] & sy[2], sx[3] & sy[3]]
            }
            GateDef::Xor(x, y) => {
                let sx = eval_sim_lit(&sim, x);
                let sy = eval_sim_lit(&sim, y);
                [sx[0] ^ sy[0], sx[1] ^ sy[1], sx[2] ^ sy[2], sx[3] ^ sy[3]]
            }
            GateDef::Ite(c, t, e) => {
                let sc = eval_sim_lit(&sim, c);
                let st = eval_sim_lit(&sim, t);
                let se = eval_sim_lit(&sim, e);
                [
                    (sc[0] & st[0]) | (!sc[0] & se[0]),
                    (sc[1] & st[1]) | (!sc[1] & se[1]),
                    (sc[2] & st[2]) | (!sc[2] & se[2]),
                    (sc[3] & st[3]) | (!sc[3] & se[3]),
                ]
            }
        };
    }
    sim
}

fn compute_active_gate_coi(
    cnf: &CanonicalCnf,
    cut: Option<usize>,
    sat: Option<&SatSolver>,
) -> Vec<bool> {
    // Level-zero values only prune speculative lemma selection. They
    // never replace a literal or its reason in an emitted RUP step.
    let value = |l| sat.map_or(0, |s| s.lit_val(dimacs_to_sat_lit(l)));
    let n = cnf.num_vars as usize;
    let mut active = vec![false; n + 1];
    for &rl in &cnf.root_lits {
        let v = rl.unsigned_abs() as usize;
        if v >= 1 && v <= n {
            active[v] = true;
        }
    }
    for v in (1..=n).rev() {
        if !active[v] || Some(v) == cut {
            continue;
        }
        let mut mark = |lit: i32| active[lit.unsigned_abs() as usize] = true;
        match cnf.gates[v] {
            GateDef::Input => {}
            GateDef::And(x, _) if value(x) == -1 => mark(x),
            GateDef::And(_, y) if value(y) == -1 => mark(y),
            GateDef::And(x, y) | GateDef::Xor(x, y) => {
                mark(x);
                mark(y);
            }
            GateDef::Ite(c, t, e) => {
                mark(c);
                let sel = value(c);
                if sel >= 0 { mark(t); }
                if sel <= 0 { mark(e); }
            }
        }
    }
    active
}

struct EquivBucket {
    reps: Vec<(usize, bool)>,
    fails: u8,
}

fn find_canon_rep(canon: &mut [(usize, bool)], mut v: usize) -> (usize, bool) {
    let mut flip = false;
    while canon[v].0 != v {
        flip ^= canon[v].1;
        v = canon[v].0;
    }
    (v, flip)
}

fn record_cegar_cex(sat: &SatSolver, cnf: &CanonicalCnf, cex_sigs: &mut [u64], lane: u32) {
    let n = cnf.num_vars as usize;
    let bit = 1u64 << lane;
    let eval_b = |s: &[u64], lit: i32| -> bool {
        let b = (s[lit.unsigned_abs() as usize] & bit) != 0;
        if lit < 0 { !b } else { b }
    };
    for v in 1..=n {
        let val = match cnf.gates[v] {
            GateDef::Input => sat.model_value(v - 1),
            GateDef::And(x, y) => eval_b(cex_sigs, x) && eval_b(cex_sigs, y),
            GateDef::Xor(x, y) => eval_b(cex_sigs, x) ^ eval_b(cex_sigs, y),
            GateDef::Ite(c, t, e) => {
                if eval_b(cex_sigs, c) { eval_b(cex_sigs, t) } else { eval_b(cex_sigs, e) }
            }
        };
        if val {
            cex_sigs[v] |= bit;
        }
    }
}

fn model_satisfies_all_roots(sat: &SatSolver, root_lits: &[i32]) -> bool {
    root_lits.iter().all(|&rl| sat.lit_val(dimacs_to_sat_lit(rl)) == 1)
}

fn collect_cert_local_cone(
    gates: &[GateDef],
    seeds: &[usize],
    limit: usize,
    queue: &mut Vec<usize>,
    out_vars: &mut Vec<usize>,
) {
    queue.clear();
    out_vars.clear();
    for &s in seeds {
        if s >= 1 && s < gates.len() && !queue.contains(&s) {
            queue.push(s);
        }
    }
    let mut head = 0usize;
    while head < queue.len() && out_vars.len() < limit {
        let v = queue[head];
        head += 1;
        let v0 = v - 1;
        if !out_vars.contains(&v0) {
            out_vars.push(v0);
        }
        if queue.len() >= limit * 2 {
            continue;
        }
        match gates[v] {
            GateDef::Input => {}
            GateDef::And(x, y) | GateDef::Xor(x, y) => {
                for ch in [x.unsigned_abs() as usize, y.unsigned_abs() as usize] {
                    if ch >= 1 && !queue.contains(&ch) {
                        queue.push(ch);
                    }
                }
            }
            GateDef::Ite(c, t, e) => {
                // Push condition first so shared MUX selectors get top priority.
                for ch in [
                    c.unsigned_abs() as usize,
                    t.unsigned_abs() as usize,
                    e.unsigned_abs() as usize,
                ] {
                    if ch >= 1 && !queue.contains(&ch) {
                        queue.push(ch);
                    }
                }
            }
        }
    }
}

#[inline]
fn sig_popcount(s: [u64; 4]) -> u32 {
    s[0].count_ones() + s[1].count_ones() + s[2].count_ones() + s[3].count_ones()
}

fn run_certified_fraig(
    sat: &mut SatSolver,
    cnf: &CanonicalCnf,
    pre_root: bool,
    small_input_mode: bool,
    deadline: Option<Instant>,
    stats: &mut CertifiedFraigStats,
) -> SolveStatus {
    let n = cnf.num_vars as usize;
    if n == 0 {
        return SolveStatus::Unknown;
    }
    let active = compute_active_gate_coi(cnf, None, None);
    let sim = simulate_gates_256(sat, cnf);

    let mut buckets: HashMap<[u64; 4], EquivBucket, BuildHasherDefault<FxHasher>> =
        HashMap::default();
    let mut canon: Vec<(usize, bool)> = (0..=n).map(|v| (v, false)).collect();
    let mut cex_sigs: Vec<u64> = vec![0u64; n + 1];
    let mut cex_count: u32 = 0;
    let mut const_fails: u32 = 0;
    let mut consecutive_fails: u32 = 0;
    let mut cone_queue: Vec<usize> = Vec::with_capacity(64);
    let mut cone_vars: Vec<usize> = Vec::with_capacity(32);

    let start_conflicts = sat.stats.conflicts;
    let start_props = sat.stats.propagations;
    let max_total_fraig_conflicts: u64 = if small_input_mode {
        400
    } else if pre_root {
        8_000
    } else {
        8_000
    };
    let max_total_fraig_props: u64 = if small_input_mode { 250_000 } else { u64::MAX };
    let per_probe_budget: u64 = if small_input_mode { 8 } else { 64 };
    let max_consec_fails: u32 = if small_input_mode { 12 } else { 24 };

    for v in 1..=n {
        if !active[v] || !sat.is_unassigned(v - 1) {
            continue;
        }
        if consecutive_fails >= max_consec_fails {
            break;
        }
        if sat.stats.conflicts - start_conflicts >= max_total_fraig_conflicts {
            break;
        }
        if sat.stats.propagations - start_props >= max_total_fraig_props {
            break;
        }
        if sat.lrat_state().is_some_and(|l| l.budget_exceeded) {
            break;
        }
        if let Some(dl) = deadline {
            if (stats.sat_checks & 31) == 0 && Instant::now() >= dl {
                return SolveStatus::Unknown;
            }
        }

        let (norm, inv) = normalize_sig(sim[v]);
        let cex_mask = if cex_count == 0 {
            0u64
        } else if cex_count >= 64 {
            !0u64
        } else {
            (1u64 << cex_count) - 1
        };

        // 1. Constant-wire candidate (`sim == 0` -> `!v`, `sim == !0` -> `v`).
        if norm == [0u64; 4] {
            if const_fails >= 16 {
                continue;
            }
            if cex_mask != 0 {
                let want = if inv { cex_mask } else { 0u64 };
                if (cex_sigs[v] & cex_mask) != want {
                    continue; // Already falsified by a recorded CEGAR counterexample!
                }
            }
            let target = if inv { Lit::pos(v - 1) } else { Lit::neg_var(v - 1) };
            collect_cert_local_cone(&cnf.gates, &[v], 24, &mut cone_queue, &mut cone_vars);
            sat.focus_vars(&cone_vars);
            let p0 = sat.stats.propagations;
            stats.sat_checks += 1;
            match sat.prove_clause_lrat(&[target], per_probe_budget, deadline) {
                ProveClauseOutcome::GlobalUnsat => return SolveStatus::Unsat,
                ProveClauseOutcome::GlobalSat => {
                    if !pre_root || model_satisfies_all_roots(sat, &cnf.root_lits) {
                        return SolveStatus::Sat;
                    }
                    if cex_count < 64 {
                        record_cegar_cex(sat, cnf, &mut cex_sigs, cex_count);
                        cex_count += 1;
                    }
                    sat.reset_to_level0();
                    const_fails += 1;
                }
                ProveClauseOutcome::Proved | ProveClauseOutcome::AlreadyImplied => {
                    stats.const_merges += 1;
                    if small_input_mode && sat.stats.propagations - p0 > 8_000 {
                        consecutive_fails += 4;
                    } else {
                        consecutive_fails = 0;
                    }
                }
                ProveClauseOutcome::Unknown => {
                    const_fails += 1;
                    consecutive_fails += 1;
                }
            }
            continue;
        }

        // In `small_input_mode`, skip 1-hot / sparse signatures (popcount <= 4 or >= 252)
        // which would trigger whole-circuit root conflicts on single values of `s`.
        if small_input_mode {
            let pc = sig_popcount(norm);
            if pc <= 4 || pc >= 252 {
                continue;
            }
        }

        // 2. Equivalence-class candidate against earliest topological representative(s).
        let Some(bucket) = buckets.get_mut(&norm) else {
            buckets.insert(norm, EquivBucket { reps: vec![(v, inv)], fails: 0 });
            continue;
        };
        if bucket.fails >= 3 {
            continue;
        }

        // Filter representatives using CEGAR counterexamples (O(1) bitwise check!).
        let mut matched_rep = None;
        for &(r_var, r_inv) in &bucket.reps {
            let (rep_root, rep_chain_flip) = find_canon_rep(&mut canon, r_var);
            let rel_inv = (r_inv ^ rep_chain_flip) ^ inv;
            if cex_mask != 0 {
                let diff = (cex_sigs[v] ^ cex_sigs[rep_root]) & cex_mask;
                let want_diff = if rel_inv { cex_mask } else { 0u64 };
                if diff != want_diff {
                    continue;
                }
            }
            matched_rep = Some((rep_root, rel_inv));
            break;
        }
        let Some((rep_root, rel_inv)) = matched_rep else {
            if bucket.reps.len() < 4 {
                bucket.reps.push((v, inv));
            }
            continue;
        };

        // If representative became fixed at level 0, test `v` as a constant directly.
        let rep_val = sat.lit_val(Lit::pos(rep_root - 1));
        if rep_val != 0 {
            let v_is_true = (rep_val == 1) ^ rel_inv;
            let target = if v_is_true { Lit::pos(v - 1) } else { Lit::neg_var(v - 1) };
            collect_cert_local_cone(&cnf.gates, &[v], 24, &mut cone_queue, &mut cone_vars);
            sat.focus_vars(&cone_vars);
            stats.sat_checks += 1;
            match sat.prove_clause_lrat(&[target], per_probe_budget, deadline) {
                ProveClauseOutcome::GlobalUnsat => return SolveStatus::Unsat,
                ProveClauseOutcome::GlobalSat => {
                    if !pre_root || model_satisfies_all_roots(sat, &cnf.root_lits) {
                        return SolveStatus::Sat;
                    }
                    if cex_count < 64 {
                        record_cegar_cex(sat, cnf, &mut cex_sigs, cex_count);
                        cex_count += 1;
                    }
                    sat.reset_to_level0();
                }
                ProveClauseOutcome::Proved | ProveClauseOutcome::AlreadyImplied => {
                    stats.const_merges += 1;
                }
                ProveClauseOutcome::Unknown => {
                    bucket.fails = bucket.fails.saturating_add(1);
                }
            }
            continue;
        }

        let la = Lit::pos(rep_root - 1);
        let lb = if rel_inv { Lit::neg_var(v - 1) } else { Lit::pos(v - 1) };
        collect_cert_local_cone(
            &cnf.gates,
            &[v, rep_root],
            32,
            &mut cone_queue,
            &mut cone_vars,
        );
        sat.focus_vars(&cone_vars);

        // Direction 1: prove `la -> lb` (`[!la, lb]`).
        stats.sat_checks += 1;
        let ok1 = match sat.prove_clause_lrat(&[la.neg(), lb], per_probe_budget, deadline) {
            ProveClauseOutcome::GlobalUnsat => return SolveStatus::Unsat,
            ProveClauseOutcome::GlobalSat => {
                if !pre_root || model_satisfies_all_roots(sat, &cnf.root_lits) {
                    return SolveStatus::Sat;
                }
                if cex_count < 64 {
                    record_cegar_cex(sat, cnf, &mut cex_sigs, cex_count);
                    cex_count += 1;
                }
                sat.reset_to_level0();
                if bucket.reps.len() < 4 {
                    bucket.reps.push((v, inv));
                }
                continue;
            }
            ProveClauseOutcome::Proved | ProveClauseOutcome::AlreadyImplied => true,
            ProveClauseOutcome::Unknown => false,
        };
        if !ok1 {
            bucket.fails = bucket.fails.saturating_add(1);
            consecutive_fails += 1;
            continue;
        }

        // Direction 2: prove `lb -> la` (`[la, !lb]`).
        stats.sat_checks += 1;
        let ok2 = match sat.prove_clause_lrat(&[la, lb.neg()], per_probe_budget, deadline) {
            ProveClauseOutcome::GlobalUnsat => return SolveStatus::Unsat,
            ProveClauseOutcome::GlobalSat => {
                if !pre_root || model_satisfies_all_roots(sat, &cnf.root_lits) {
                    return SolveStatus::Sat;
                }
                if cex_count < 64 {
                    record_cegar_cex(sat, cnf, &mut cex_sigs, cex_count);
                    cex_count += 1;
                }
                sat.reset_to_level0();
                if bucket.reps.len() < 4 {
                    bucket.reps.push((v, inv));
                }
                continue;
            }
            ProveClauseOutcome::Proved | ProveClauseOutcome::AlreadyImplied => true,
            ProveClauseOutcome::Unknown => false,
        };
        if ok2 {
            canon[v] = (rep_root, rel_inv);
            stats.merges += 1;
            bucket.fails = 0;
            consecutive_fails = 0;
        } else {
            bucket.fails = bucket.fails.saturating_add(1);
            consecutive_fails += 1;
        }
    }

    SolveStatus::Unknown
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum CcNormSig {
    Const(bool),
    Lit(i32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum CcGateKey {
    And(i32, i32),
    Xor(i32, i32),
    Ite(i32, i32, i32),
}

#[inline]
fn cc_neg_sig(s: CcNormSig) -> CcNormSig {
    match s {
        CcNormSig::Const(b) => CcNormSig::Const(!b),
        CcNormSig::Lit(l) => CcNormSig::Lit(-l),
    }
}

#[inline]
fn find_canon_rep_ro(canon: &[(usize, bool)], mut v: usize) -> (usize, bool) {
    let mut flip = false;
    while canon[v].0 != v {
        flip ^= canon[v].1;
        v = canon[v].0;
    }
    (v, flip)
}

#[inline]
fn cc_uf_union(uf: &mut [(usize, bool)], sat: &SatSolver, a: usize, b: usize, flip: bool) {
    let (ra, fa) = find_canon_rep_ro(uf, a);
    let (rb, fb) = find_canon_rep_ro(uf, b);
    if ra == rb {
        return;
    }
    let ea = sat.is_eliminated(ra - 1);
    let eb = sat.is_eliminated(rb - 1);
    if (ea, ra) > (eb, rb) {
        uf[ra] = (rb, fa ^ fb ^ flip);
    } else {
        uf[rb] = (ra, fa ^ fb ^ flip);
    }
}

#[inline]
fn cc_norm_lit(lit: i32, sat: &SatSolver, uf: &[(usize, bool)]) -> CcNormSig {
    let v = lit.unsigned_abs() as usize;
    let mut flip = lit < 0;
    let (root, uflip) = find_canon_rep_ro(uf, v);
    flip ^= uflip;
    match sat.lit_val(Lit::pos(root - 1)) {
        1 => CcNormSig::Const(!flip),
        -1 => CcNormSig::Const(flip),
        _ => CcNormSig::Lit(if flip { -(root as i32) } else { root as i32 }),
    }
}

#[inline]
fn cc_norm_and(a: CcNormSig, b: CcNormSig) -> Result<CcNormSig, (CcGateKey, bool)> {
    match (a, b) {
        (CcNormSig::Const(false), _) | (_, CcNormSig::Const(false)) => Ok(CcNormSig::Const(false)),
        (CcNormSig::Const(true), w) | (w, CcNormSig::Const(true)) => Ok(w),
        (CcNormSig::Lit(la), CcNormSig::Lit(lb)) => {
            if la == lb {
                Ok(CcNormSig::Lit(la))
            } else if la == -lb {
                Ok(CcNormSig::Const(false))
            } else {
                let key = if la < lb {
                    CcGateKey::And(la, lb)
                } else {
                    CcGateKey::And(lb, la)
                };
                Err((key, false))
            }
        }
    }
}

#[inline]
fn cc_norm_or(a: CcNormSig, b: CcNormSig) -> Result<CcNormSig, (CcGateKey, bool)> {
    match cc_norm_and(cc_neg_sig(a), cc_neg_sig(b)) {
        Ok(s) => Ok(cc_neg_sig(s)),
        Err((k, f)) => Err((k, !f)),
    }
}

#[inline]
fn cc_norm_xor(a: CcNormSig, b: CcNormSig) -> Result<CcNormSig, (CcGateKey, bool)> {
    match (a, b) {
        (CcNormSig::Const(false), w) | (w, CcNormSig::Const(false)) => Ok(w),
        (CcNormSig::Const(true), w) | (w, CcNormSig::Const(true)) => Ok(cc_neg_sig(w)),
        (CcNormSig::Lit(la), CcNormSig::Lit(lb)) => {
            if la == lb {
                Ok(CcNormSig::Const(false))
            } else if la == -lb {
                Ok(CcNormSig::Const(true))
            } else {
                let flip = (la < 0) ^ (lb < 0);
                let va = la.abs();
                let vb = lb.abs();
                let key = if va < vb {
                    CcGateKey::Xor(va, vb)
                } else {
                    CcGateKey::Xor(vb, va)
                };
                Err((key, flip))
            }
        }
    }
}

#[inline]
fn cc_norm_ite(
    c: CcNormSig,
    t: CcNormSig,
    e: CcNormSig,
) -> Result<CcNormSig, (CcGateKey, bool)> {
    if c == CcNormSig::Const(true) {
        return Ok(t);
    }
    if c == CcNormSig::Const(false) {
        return Ok(e);
    }
    if t == e {
        return Ok(t);
    }
    if t == cc_neg_sig(e) {
        return cc_norm_xor(c, e);
    }
    if t == CcNormSig::Const(true) || c == t {
        return cc_norm_or(c, e);
    }
    if t == CcNormSig::Const(false) || c == cc_neg_sig(t) {
        return cc_norm_and(cc_neg_sig(c), e);
    }
    if e == CcNormSig::Const(false) || c == e {
        return cc_norm_and(c, t);
    }
    if e == CcNormSig::Const(true) || c == cc_neg_sig(e) {
        return cc_norm_or(cc_neg_sig(c), t);
    }
    let (CcNormSig::Lit(lc), CcNormSig::Lit(lt), CcNormSig::Lit(le)) = (c, t, e) else {
        unreachable!()
    };
    let (c_pos, t1, e1) = if lc < 0 { (-lc, le, lt) } else { (lc, lt, le) };
    let (flip, t_norm, e_norm) = if t1 < 0 {
        (true, -t1, -e1)
    } else {
        (false, t1, e1)
    };
    Err((CcGateKey::Ite(c_pos, t_norm, e_norm), flip))
}

fn cc_key_has_eliminated(key: CcGateKey, sat: &SatSolver) -> bool {
    match key {
        CcGateKey::And(x, y) | CcGateKey::Xor(x, y) => {
            sat.is_eliminated(x.unsigned_abs() as usize - 1)
                || sat.is_eliminated(y.unsigned_abs() as usize - 1)
        }
        CcGateKey::Ite(c, t, e) => {
            sat.is_eliminated(c.unsigned_abs() as usize - 1)
                || sat.is_eliminated(t.unsigned_abs() as usize - 1)
                || sat.is_eliminated(e.unsigned_abs() as usize - 1)
        }
    }
}

/// Pure-RUP certified structural gate congruence closure (`+0` TCB rules):
/// Sweeps active gates in `cnf.gates` modulo level-0 constants, ELS contractions, and active
/// binary equivalences, collapsing constant-folded and structurally congruent gates via
/// `prove_clause_lrat(..., 4, deadline)`.
fn certified_congruence_closure(
    sat: &mut SatSolver,
    cnf: &CanonicalCnf,
    deadline: Option<Instant>,
    stats: &mut CertifiedFraigStats,
) -> (SolveStatus, usize) {
    let n = cnf.num_vars as usize;
    if n == 0 {
        return (SolveStatus::Unknown, 0);
    }
    if sat.lrat_state().is_some_and(|l| l.budget_exceeded) {
        return (SolveStatus::Unknown, 0);
    }

    let active = compute_active_gate_coi(cnf, None, None);
    let mut uf: Vec<(usize, bool)> = (0..=n).map(|v| (v, false)).collect();
    for (v1, v2, inv) in sat.collect_known_equivalences() {
        if v1 <= n && v2 <= n {
            cc_uf_union(&mut uf, sat, v1, v2, inv);
        }
    }

    let mut table: FxMap<CcGateKey, (usize, bool)> = FxMap::default();
    let mut cc_merges = 0usize;
    let start_conflicts = sat.stats.conflicts;
    let max_cc_conflicts = 1_000u64;

    for v in 1..=n {
        if !active[v] || sat.is_eliminated(v - 1) || sat.lit_val(Lit::pos(v - 1)) != 0 {
            continue;
        }
        if sat.stats.conflicts - start_conflicts >= max_cc_conflicts {
            break;
        }
        if sat.lrat_state().is_some_and(|l| l.budget_exceeded) {
            break;
        }
        if let Some(dl) = deadline {
            if (v & 63) == 0 && Instant::now() >= dl {
                break;
            }
        }

        let norm = match cnf.gates[v] {
            GateDef::Input => continue,
            GateDef::And(x, y) => {
                cc_norm_and(cc_norm_lit(x, sat, &uf), cc_norm_lit(y, sat, &uf))
            }
            GateDef::Xor(x, y) => {
                cc_norm_xor(cc_norm_lit(x, sat, &uf), cc_norm_lit(y, sat, &uf))
            }
            GateDef::Ite(c, t, e) => cc_norm_ite(
                cc_norm_lit(c, sat, &uf),
                cc_norm_lit(t, sat, &uf),
                cc_norm_lit(e, sat, &uf),
            ),
        };

        match norm {
            Ok(CcNormSig::Const(b)) => {
                let target = if b {
                    Lit::pos(v - 1)
                } else {
                    Lit::neg_var(v - 1)
                };
                stats.sat_checks += 1;
                match sat.prove_clause_lrat(&[target], 4, deadline) {
                    ProveClauseOutcome::GlobalUnsat => return (SolveStatus::Unsat, cc_merges),
                    ProveClauseOutcome::GlobalSat => return (SolveStatus::Sat, cc_merges),
                    ProveClauseOutcome::Proved | ProveClauseOutcome::AlreadyImplied => {
                        stats.const_merges += 1;
                        cc_merges += 1;
                    }
                    ProveClauseOutcome::Unknown => {}
                }
            }
            Ok(CcNormSig::Lit(rep_lit)) => {
                let rep_v = rep_lit.unsigned_abs() as usize;
                let rel_inv = rep_lit < 0;
                if rep_v == v || sat.is_eliminated(rep_v - 1) {
                    continue;
                }
                let la = Lit::pos(rep_v - 1);
                let lb = if rel_inv {
                    Lit::neg_var(v - 1)
                } else {
                    Lit::pos(v - 1)
                };
                stats.sat_checks += 1;
                let ok1 = match sat.prove_clause_lrat(&[la.neg(), lb], 4, deadline) {
                    ProveClauseOutcome::GlobalUnsat => return (SolveStatus::Unsat, cc_merges),
                    ProveClauseOutcome::GlobalSat => return (SolveStatus::Sat, cc_merges),
                    ProveClauseOutcome::Proved | ProveClauseOutcome::AlreadyImplied => true,
                    ProveClauseOutcome::Unknown => false,
                };
                if !ok1 {
                    continue;
                }
                stats.sat_checks += 1;
                let ok2 = match sat.prove_clause_lrat(&[la, lb.neg()], 4, deadline) {
                    ProveClauseOutcome::GlobalUnsat => return (SolveStatus::Unsat, cc_merges),
                    ProveClauseOutcome::GlobalSat => return (SolveStatus::Sat, cc_merges),
                    ProveClauseOutcome::Proved | ProveClauseOutcome::AlreadyImplied => true,
                    ProveClauseOutcome::Unknown => false,
                };
                if ok2 {
                    cc_uf_union(&mut uf, sat, v, rep_v, rel_inv);
                    stats.merges += 1;
                    cc_merges += 1;
                }
            }
            Err((key, flip)) => {
                if cc_key_has_eliminated(key, sat) {
                    continue;
                }
                let Some(&(rep_v, rep_flip)) = table.get(&key) else {
                    table.insert(key, (v, flip));
                    continue;
                };
                let (rep_root, chain_flip) = find_canon_rep_ro(&uf, rep_v);
                let rel_inv = (rep_flip ^ chain_flip) ^ flip;
                let rep_val = sat.lit_val(Lit::pos(rep_root - 1));
                if rep_val != 0 {
                    let v_is_true = (rep_val == 1) ^ rel_inv;
                    let target = if v_is_true {
                        Lit::pos(v - 1)
                    } else {
                        Lit::neg_var(v - 1)
                    };
                    stats.sat_checks += 1;
                    match sat.prove_clause_lrat(&[target], 4, deadline) {
                        ProveClauseOutcome::GlobalUnsat => return (SolveStatus::Unsat, cc_merges),
                        ProveClauseOutcome::GlobalSat => return (SolveStatus::Sat, cc_merges),
                        ProveClauseOutcome::Proved | ProveClauseOutcome::AlreadyImplied => {
                            stats.const_merges += 1;
                            cc_merges += 1;
                        }
                        ProveClauseOutcome::Unknown => {}
                    }
                    continue;
                }
                if rep_root == v || sat.is_eliminated(rep_root - 1) {
                    continue;
                }
                let la = Lit::pos(rep_root - 1);
                let lb = if rel_inv {
                    Lit::neg_var(v - 1)
                } else {
                    Lit::pos(v - 1)
                };
                stats.sat_checks += 1;
                let ok1 = match sat.prove_clause_lrat(&[la.neg(), lb], 4, deadline) {
                    ProveClauseOutcome::GlobalUnsat => return (SolveStatus::Unsat, cc_merges),
                    ProveClauseOutcome::GlobalSat => return (SolveStatus::Sat, cc_merges),
                    ProveClauseOutcome::Proved | ProveClauseOutcome::AlreadyImplied => true,
                    ProveClauseOutcome::Unknown => false,
                };
                if !ok1 {
                    continue;
                }
                stats.sat_checks += 1;
                let ok2 = match sat.prove_clause_lrat(&[la, lb.neg()], 4, deadline) {
                    ProveClauseOutcome::GlobalUnsat => return (SolveStatus::Unsat, cc_merges),
                    ProveClauseOutcome::GlobalSat => return (SolveStatus::Sat, cc_merges),
                    ProveClauseOutcome::Proved | ProveClauseOutcome::AlreadyImplied => true,
                    ProveClauseOutcome::Unknown => false,
                };
                if ok2 {
                    cc_uf_union(&mut uf, sat, v, rep_root, rel_inv);
                    stats.merges += 1;
                    cc_merges += 1;
                }
            }
        }
    }

    (SolveStatus::Unknown, cc_merges)
}





#[test]
fn canonical_cache_hits_preserve_polarity_and_original_ids() {
    let mut bb = CanonicalBitBlaster::new();
    let x = Wire::Lit(bb.next_var());
    let y = Wire::Lit(bb.next_var());
    let c = Wire::Lit(bb.next_var());
    let a = bb.mk_and(x, y);
    let b = bb.mk_xor(x, y);
    let m = bb.mk_ite(c, x, y);
    assert_eq!(bb.mk_and(y, x), a);
    assert_eq!(bb.mk_xor(y, x.not()), b.not());
    assert_eq!(bb.mk_ite(c.not(), y, x), m);
    assert_eq!(bb.mk_ite(c, x.not(), y.not()), m.not());
    assert_eq!(bb.num_vars, 6);
    assert_eq!(bb.first_cid, [0, 1, 1, 1, 1, 4, 8]);
    assert_eq!(bb.num_clauses, 13);
}

#[test]
fn prefix_reuse_checks_operands_liveness_and_current_symbol_names() {
    use crate::bindag::EvbdBuilder;

    fn slab(name: &str, swap: bool, constant: u8, extra: bool, invert: bool) -> Vec<u8> {
        let mut b = EvbdBuilder::new();
        let x = b.sym_bool(name);
        let y = b.sym_bool("y");
        let z = b.sym_bool("z");
        let word = b.sym_bv("word", 128);
        let c = b.bv_wide(&[constant; 16], 128);
        let eq = b.binary(OP_EQ, SORT_BOOL, 1, word, c);
        let args = if swap { [x, z, y] } else { [x, y, z] };
        let mut node = b.nary(OP_ITE, SORT_BOOL, 1, 0, &args);
        for _ in 0..4200 {
            node = b.nary(OP_ITE, SORT_BOOL, 1, 0, &[node, x, y]);
        }
        let root = if invert { b.unary(OP_NOT, SORT_BOOL, 1, node, 0) } else { node };
        if extra { b.finish(&[root, eq]) } else { b.finish(&[root]) }
    }

    let mut cache = None;
    for (name, swap, constant, extra, invert) in [
        ("x", false, 1, true, false),
        ("renamed", false, 1, true, true), // same prefix, new tail
        ("x", true, 1, true, false),       // different indirect arguments
        ("x", true, 2, true, false),       // changed wide constant
        ("x", true, 2, false, false),      // changed root liveness
    ] {
        let data = slab(name, swap, constant, extra, invert);
        let dag = parse_pure_bv_evbd(&data).ok().unwrap();
        let cold = bitblast_pure_bv_evbd(&dag, None, None).unwrap().unwrap();
        let warm = bitblast_pure_bv_evbd(&dag, None, Some(&mut cache)).unwrap().unwrap();
        assert!(cache.is_some());
        assert_eq!(warm.sym_wires[0].0, name);
        assert_eq!(warm.num_vars, cold.num_vars);
        assert_eq!(warm.first_cid, cold.first_cid);
        assert_eq!(warm.root_lits, cold.root_lits);
        assert_eq!(warm.materialize().lit_pool, cold.materialize().lit_pool);
    }
}
