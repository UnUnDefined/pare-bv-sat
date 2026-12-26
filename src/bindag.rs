//! Zero-dependency `EVBD` v1 binary-DAG direct-to-AXIG decoder, solver, and `--serve-bin`
//! framing / Linux `memfd` (`SCM_RIGHTS` + `mmap`) IPC transport for `pare-bv-sat`.
//!
//! Directly lowers Eviscerate's compact binary DAG slab (`EVBD` v1) into `Smt2Ctx` in a
//! single linear pass over `0..num_nodes` with zero SMT-LIB2 ASCII formatting, zero JSON
//! escaping, and zero S-expression re-parsing, reusing 100% of `pare-bv-sat`'s Track C
//! optimizations (RingPoly CSE, bvmul specialization, 256b exhaustive eval, bvudiv rules,
//! early SAT probe, FRAIG, COI lane decomposition, bounded QF_AUFBV lazy Ackermannization,
//! and wave-coalesced zero-trust `cut_plan`).

use std::collections::{HashMap, HashSet};
use std::io::{BufRead, BufReader, Read, Write};
use std::time::{Duration, Instant};

use crate::aig::{Signal, coi_partition_and_solve_opts};
use crate::bv::Bv;
use crate::consensus::BitwuzlaWorker;
use crate::sat::SolveStatus;
use crate::smt2_parser::{
    CutPlanOptions, DeclSort, LowerError, NamedDef, OwnedSexp, Smt2Ctx, Smt2SolveResult, TermVal,
    UfSig, UnsignedCmp, UnsupportedTheory, build_cut_plan_from_parts, discover_cut_lemmas,
    owned_sexp_to_smt2, sym_to_owned_sexp, unsupported_result,
};
use crate::smt2_ring::{U256, UInterval};

// ---------------------------------------------------------------------------
// EVBD v1 Wire Format Constants
// ---------------------------------------------------------------------------

pub const MAGIC: &[u8; 4] = b"EVBD";
pub const VERSION: u16 = 1;
pub const HEADER_SIZE: usize = 48;
pub const NODE_SIZE: usize = 12;

pub const FLAG_HAS_ARRAYS: u16 = 1 << 0;
pub const FLAG_HAS_UF: u16 = 1 << 1;
pub const FLAG_HAS_CRC32: u16 = 1 << 2;
const KNOWN_FLAGS_MASK: u16 = FLAG_HAS_ARRAYS | FLAG_HAS_UF | FLAG_HAS_CRC32;

pub const SORT_BOOL: u8 = 0;
pub const SORT_BV: u8 = 1;
pub const SORT_ARRAY: u8 = 2;

pub const ARITY_EXT: u8 = 63;

// Canonical EVBD v1 opcodes (`0..=54`).
pub const OP_TRUE: u8 = 0;
pub const OP_FALSE: u8 = 1;
pub const OP_SYM: u8 = 2;
pub const OP_BNUM: u8 = 3;
pub const OP_BNUM_WIDE: u8 = 4;
pub const OP_EQ: u8 = 5;
pub const OP_DISTINCT: u8 = 6;
pub const OP_ITE: u8 = 7;
pub const OP_AND: u8 = 8;
pub const OP_OR: u8 = 9;
pub const OP_XOR: u8 = 10;
pub const OP_NOT: u8 = 11;
pub const OP_IMPLIES: u8 = 12;
pub const OP_BNEG: u8 = 13;
pub const OP_BNOT: u8 = 14;
pub const OP_BADD: u8 = 15;
pub const OP_BSUB: u8 = 16;
pub const OP_BMUL: u8 = 17;
pub const OP_BUDIV: u8 = 18;
pub const OP_BUREM: u8 = 19;
pub const OP_BSDIV: u8 = 20;
pub const OP_BSREM: u8 = 21;
pub const OP_BSMOD: u8 = 22;
pub const OP_BAND: u8 = 23;
pub const OP_BOR: u8 = 24;
pub const OP_BXOR: u8 = 25;
pub const OP_BNAND: u8 = 26;
pub const OP_BNOR: u8 = 27;
pub const OP_BXNOR: u8 = 28;
pub const OP_BCOMP: u8 = 29;
pub const OP_BSHL: u8 = 30;
pub const OP_BLSHR: u8 = 31;
pub const OP_BASHR: u8 = 32;
pub const OP_ULT: u8 = 33;
pub const OP_ULEQ: u8 = 34;
pub const OP_UGT: u8 = 35;
pub const OP_UGEQ: u8 = 36;
pub const OP_SLT: u8 = 37;
pub const OP_SLEQ: u8 = 38;
pub const OP_SGT: u8 = 39;
pub const OP_SGEQ: u8 = 40;
pub const OP_CONCAT: u8 = 41;
pub const OP_EXTRACT: u8 = 42;
pub const OP_ZERO_EXT: u8 = 43;
pub const OP_SIGN_EXT: u8 = 44;
pub const OP_ROTATE_LEFT: u8 = 45;
pub const OP_ROTATE_RIGHT: u8 = 46;
pub const OP_REPEAT: u8 = 47;
pub const OP_BREDOR: u8 = 48;
pub const OP_BREDAND: u8 = 49;
pub const OP_SELECT: u8 = 50;
pub const OP_STORE: u8 = 51;
pub const OP_UF_APP: u8 = 52;
pub const OP_EXT_ROTATE_LEFT: u8 = 53;
pub const OP_EXT_ROTATE_RIGHT: u8 = 54;
pub const MAX_OPCODE: u8 = OP_EXT_ROTATE_RIGHT;

// `--serve-bin` request flags (wire protocol §5.1 / §5.2).
pub const REQ_FLAG_PRODUCE_MODEL: u32 = 0x01;
pub const REQ_FLAG_FRAIG: u32 = 0x02;
pub const REQ_FLAG_EMIT_CUTS: u32 = 0x04;
/// Opt-in Mode B (`--sock-fd`) flag: when set, a 16-byte little-endian `EvbdCutOptsExt`
/// (`coalesce_lane_group`, `coalesce_max_steps`, `hard_max_cut_steps`, `max_cut_plan_bytes`)
/// immediately follows the 16-byte `EvbdReqHdr`. Legacy 16-byte frames leave this bit 0.
pub const REQ_FLAG_HAS_CUT_OPTS: u32 = 0x08;
pub const REQ_FLAG_EMIT_CERT: u32 = 0x10;
pub const EVBD_FLAG_EMIT_CERT: u32 = REQ_FLAG_EMIT_CERT;
/// Opt-in `--serve-bin` flag: emit cert reply using raw binary `R <json_len> <n_blobs> ...`
/// framing on stdout (zero base64 encoding overhead).
pub const REQ_FLAG_BIN_CERT_REPLY: u32 = 0x20;
/// Opt-in Linux Mode B (`--sock-fd`) flag: pack cert blobs into a `memfd_create` fd and send
/// via `SCM_RIGHTS` back on `sock_fd` (16-byte `ECRT` header), writing NDJSON metadata on stdout.
pub const REQ_FLAG_MEMFD_CERT_REPLY: u32 = 0x40;

/// Maximum accepted inline/memfd EVBD slab size (512 MiB) to guard against bogus framing headers.
pub const MAX_SLAB_BYTES: usize = 512 * 1024 * 1024;

// ---------------------------------------------------------------------------
// IEEE 802.3 CRC-32 (`0xEDB88320`)
// ---------------------------------------------------------------------------

const CRC32_TABLE: [u32; 256] = {
    let mut t = [0u32; 256];
    let mut i = 0usize;
    while i < 256 {
        let mut c = i as u32;
        let mut k = 0;
        while k < 8 {
            c = if (c & 1) != 0 {
                (c >> 1) ^ 0xEDB8_8320
            } else {
                c >> 1
            };
            k += 1;
        }
        t[i] = c;
        i += 1;
    }
    t
};

// Row k is the contribution of one byte followed by k zero bytes.
// Slicing by eight breaks the per-byte dependency on long EVBD slabs.
const CRC32_SLICES: [[u32; 256]; 8] = {
    let mut slices = [CRC32_TABLE; 8];
    let mut k = 1;
    while k < 8 {
        let mut i = 0;
        while i < 256 {
            let c = slices[k - 1][i];
            slices[k][i] = CRC32_TABLE[(c & 255) as usize] ^ (c >> 8);
            i += 1;
        }
        k += 1;
    }
    slices
};

/// Fast table-driven IEEE 802.3 CRC-32 over a byte slice.
pub fn crc32(data: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    let (chunks, tail) = data.as_chunks::<8>();
    for &bytes in chunks {
        let mut x = u64::from_le_bytes(bytes) ^ u64::from(crc);
        crc = 0;
        for table in CRC32_SLICES.iter().rev() {
            crc ^= table[(x & 255) as usize];
            x >>= 8;
        }
    }
    for &b in tail {
        crc = CRC32_TABLE[((crc ^ b as u32) & 0xFF) as usize] ^ (crc >> 8);
    }
    !crc
}

#[inline]
fn align4_checked(n: usize) -> Option<usize> {
    n.checked_add(3).map(|v| v & !3)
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

// ---------------------------------------------------------------------------
// Validated Zero-Copy EVBD View
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy)]
struct NodeView {
    op: u8,
    sort_kind: u8,
    arity_raw: u8,
    width: u16,
    arg0: u32,
    arg1: u32,
}

struct ParsedEvbd<'a> {
    flags: u16,
    num_nodes: usize,
    nodes_sec: &'a [u8],
    args_sec: &'a [u8],
    const_sec: &'a [u8],
    roots: Vec<usize>,
    symbols: Vec<&'a str>,
}

impl<'a> ParsedEvbd<'a> {
    #[inline]
    fn node(&self, idx: usize) -> NodeView {
        let base = idx * NODE_SIZE;
        let op = self.nodes_sec[base];
        let fa = self.nodes_sec[base + 1];
        NodeView {
            op,
            sort_kind: fa >> 6,
            arity_raw: fa & 0x3F,
            width: read_u16(self.nodes_sec, base + 2),
            arg0: read_u32(self.nodes_sec, base + 4),
            arg1: read_u32(self.nodes_sec, base + 8),
        }
    }

    /// Populate `out` with validated child node IDs for non-leaf node `n` (already bounds-checked).
    #[inline]
    fn fill_children(&self, n: NodeView, out: &mut Vec<usize>) {
        out.clear();
        if n.op <= OP_BNUM_WIDE {
            return;
        }
        if n.op == OP_UF_APP || n.arity_raw >= 3 {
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

    fn node_decl_sort(&self, n: NodeView) -> Result<DeclSort, String> {
        match n.sort_kind {
            SORT_BOOL => Ok(DeclSort::Bool),
            SORT_BV => Ok(DeclSort::BitVec(n.width as usize)),
            SORT_ARRAY => {
                let elem_w = n.arg1 as usize;
                if elem_w == 0 || elem_w > u16::MAX as usize {
                    return Err(format!("invalid array elem_w {elem_w}"));
                }
                Ok(DeclSort::Array {
                    key_w: n.width as usize,
                    val_is_bool: false,
                    val_w: elem_w,
                })
            }
            sk => Err(format!("invalid sort_kind {sk}")),
        }
    }

    /// Extract constant `U256` + width for `OP_BNUM` / `OP_BNUM_WIDE` nodes of width `<= 256`.
    fn node_const_u256(&self, idx: usize) -> Option<(U256, usize)> {
        let n = self.node(idx);
        let w = n.width as usize;
        if n.sort_kind != SORT_BV || w == 0 || w > 256 {
            return None;
        }
        match n.op {
            OP_BNUM => {
                let v = (n.arg0 as u64) | ((n.arg1 as u64) << 32);
                Some((U256::from_u128(v as u128).bitand(U256::mask(w)), w))
            }
            OP_BNUM_WIDE => {
                let off = n.arg0 as usize;
                let len = n.arg1 as usize;
                let bytes = &self.const_sec[off..off + len];
                let mut lo = 0u128;
                let mut hi = 0u128;
                for (i, &b) in bytes.iter().enumerate() {
                    if i < 16 {
                        lo |= (b as u128) << (i * 8);
                    } else if i < 32 {
                        hi |= (b as u128) << ((i - 16) * 8);
                    }
                }
                Some((U256 { hi, lo }.bitand(U256::mask(w)), w))
            }
            _ => None,
        }
    }
}

/// Strictly validate an `EVBD` v1 binary slab (fail-closed on any violation of §4 invariants).
fn parse_evbd<'a>(slab: &'a [u8]) -> Result<ParsedEvbd<'a>, String> {
    if slab.len() < HEADER_SIZE {
        return Err("EVBD slab shorter than 48-byte header".to_string());
    }
    if &slab[0..4] != MAGIC {
        return Err("bad EVBD magic".to_string());
    }
    let version = read_u16(slab, 4);
    if version != VERSION {
        return Err(format!("unsupported EVBD version {version}"));
    }
    let flags = read_u16(slab, 6);
    if (flags & !KNOWN_FLAGS_MASK) != 0 {
        return Err(format!("unsupported EVBD header flags {flags:#06x}"));
    }
    let reserved = read_u64(slab, 40);
    if reserved != 0 {
        return Err(format!("non-zero EVBD reserved header field {reserved:#x}"));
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
        return Err("EVBD slab must contain at least 1 root".to_string());
    }

    let nodes_off = HEADER_SIZE;
    let nodes_len = num_nodes
        .checked_mul(NODE_SIZE)
        .ok_or_else(|| "EVBD nodes section overflow".to_string())?;
    let args_off = nodes_off
        .checked_add(nodes_len)
        .ok_or_else(|| "EVBD args offset overflow".to_string())?;
    let args_len = num_args
        .checked_mul(4)
        .ok_or_else(|| "EVBD args section overflow".to_string())?;
    let roots_off = args_off
        .checked_add(args_len)
        .ok_or_else(|| "EVBD roots offset overflow".to_string())?;
    let roots_len = num_roots
        .checked_mul(4)
        .ok_or_else(|| "EVBD roots section overflow".to_string())?;
    let syms_off = roots_off
        .checked_add(roots_len)
        .ok_or_else(|| "EVBD symbols offset overflow".to_string())?;
    let syms_len = num_symbols
        .checked_mul(8)
        .ok_or_else(|| "EVBD symbols section overflow".to_string())?;
    let const_off = syms_off
        .checked_add(syms_len)
        .ok_or_else(|| "EVBD const offset overflow".to_string())?;
    let const_padded =
        align4_checked(const_bytes).ok_or_else(|| "EVBD const padding overflow".to_string())?;
    let str_off = const_off
        .checked_add(const_padded)
        .ok_or_else(|| "EVBD string offset overflow".to_string())?;
    let str_padded =
        align4_checked(str_bytes).ok_or_else(|| "EVBD string padding overflow".to_string())?;
    let expected_total = str_off
        .checked_add(str_padded)
        .ok_or_else(|| "EVBD total_bytes overflow".to_string())?;

    if total_bytes != expected_total || slab.len() != total_bytes {
        return Err(format!(
            "EVBD length mismatch: header={total_bytes}, expected={expected_total}, actual={}",
            slab.len()
        ));
    }
    if (flags & FLAG_HAS_CRC32) != 0 {
        let got = crc32(&slab[HEADER_SIZE..]);
        if got != stored_crc {
            return Err(format!(
                "EVBD CRC32 mismatch: expected={stored_crc:#010x}, got={got:#010x}"
            ));
        }
    }

    let nodes_sec = &slab[nodes_off..args_off];
    let args_sec = &slab[args_off..roots_off];
    let roots_sec = &slab[roots_off..syms_off];
    let syms_sec = &slab[syms_off..const_off];
    let const_sec = &slab[const_off..const_off + const_bytes];
    let str_sec = &slab[str_off..str_off + str_bytes];

    // Validate Symbol Table + UTF-8 names.
    let mut symbols = Vec::with_capacity(num_symbols);
    for s in 0..num_symbols {
        let off = read_u32(syms_sec, s * 8) as usize;
        let len = read_u32(syms_sec, s * 8 + 4) as usize;
        let end = off
            .checked_add(len)
            .ok_or_else(|| format!("EVBD symbol {s} span overflow"))?;
        if end > str_sec.len() {
            return Err(format!("EVBD symbol {s} span out of bounds"));
        }
        let name = std::str::from_utf8(&str_sec[off..end])
            .map_err(|_| format!("EVBD symbol {s} is not valid UTF-8"))?;
        symbols.push(name);
    }

    // Validate every NodeRec (op, sort_kind, width, arity, bounds, topological child < i).
    for i in 0..num_nodes {
        let base = i * NODE_SIZE;
        let op = nodes_sec[base];
        if op > MAX_OPCODE {
            return Err(format!("EVBD node {i}: unknown opcode {op}"));
        }
        let fa = nodes_sec[base + 1];
        let sort_kind = fa >> 6;
        let arity_raw = fa & 0x3F;
        let width = read_u16(nodes_sec, base + 2) as usize;
        let arg0 = read_u32(nodes_sec, base + 4);
        let arg1 = read_u32(nodes_sec, base + 8);

        match sort_kind {
            SORT_BOOL => {
                if width != 1 {
                    return Err(format!("EVBD node {i}: Bool node must have width 1, got {width}"));
                }
            }
            SORT_BV => {
                if width == 0 {
                    return Err(format!("EVBD node {i}: BitVec width must be >= 1"));
                }
            }
            SORT_ARRAY => {
                if width == 0 {
                    return Err(format!("EVBD node {i}: Array index width must be >= 1"));
                }
                if matches!(op, OP_SYM | OP_ITE | OP_STORE) && (arg1 == 0 || arg1 > u16::MAX as u32) {
                    return Err(format!(
                        "EVBD node {i}: Array elem_w out of range (1..=65535): {arg1}"
                    ));
                }
            }
            _ => return Err(format!("EVBD node {i}: reserved sort_kind {sort_kind}")),
        }

        if op <= OP_BNUM_WIDE {
            if arity_raw != 0 {
                return Err(format!(
                    "EVBD node {i}: leaf op {op} must have arity 0, got {arity_raw}"
                ));
            }
            match op {
                OP_TRUE | OP_FALSE => {
                    if sort_kind != SORT_BOOL {
                        return Err(format!("EVBD node {i}: Bool literal has non-Bool sort"));
                    }
                }
                OP_SYM => {
                    if (arg0 as usize) >= num_symbols {
                        return Err(format!(
                            "EVBD node {i}: symbol id {arg0} out of bounds (num_symbols={num_symbols})"
                        ));
                    }
                }
                OP_BNUM => {
                    if sort_kind != SORT_BV {
                        return Err(format!("EVBD node {i}: OP_BNUM has non-BV sort"));
                    }
                }
                OP_BNUM_WIDE => {
                    if sort_kind != SORT_BV {
                        return Err(format!("EVBD node {i}: OP_BNUM_WIDE has non-BV sort"));
                    }
                    let off = arg0 as usize;
                    let len = arg1 as usize;
                    let max_bytes = width.div_ceil(8);
                    if len == 0 || len > max_bytes {
                        return Err(format!(
                            "EVBD node {i}: OP_BNUM_WIDE byte_len {len} invalid for width {width}"
                        ));
                    }
                    let end = off
                        .checked_add(len)
                        .ok_or_else(|| format!("EVBD node {i}: const span overflow"))?;
                    if end > const_sec.len() {
                        return Err(format!("EVBD node {i}: const span out of bounds"));
                    }
                }
                _ => unreachable!(),
            }
        } else {
            let count: usize;
            if op == OP_UF_APP || arity_raw >= 3 {
                let mut off = arg0 as usize;
                count = if arity_raw == ARITY_EXT {
                    if off >= num_args {
                        return Err(format!("EVBD node {i}: extended arity offset out of bounds"));
                    }
                    let c = read_u32(args_sec, off * 4) as usize;
                    off += 1;
                    c
                } else {
                    arity_raw as usize
                };
                if count == 0 {
                    return Err(format!("EVBD node {i}: non-leaf op {op} has 0 arguments"));
                }
                let end = off
                    .checked_add(count)
                    .ok_or_else(|| format!("EVBD node {i}: args arena slice overflow"))?;
                if end > num_args {
                    return Err(format!("EVBD node {i}: args arena slice out of bounds"));
                }
                for k in 0..count {
                    let cid = read_u32(args_sec, (off + k) * 4) as usize;
                    if cid >= i {
                        return Err(format!(
                            "EVBD node {i}: non-topological child reference {cid} >= {i}"
                        ));
                    }
                }
                if op == OP_UF_APP && (arg1 as usize) >= num_symbols {
                    return Err(format!(
                        "EVBD node {i}: UF symbol id {arg1} out of bounds (num_symbols={num_symbols})"
                    ));
                }
            } else if arity_raw == 1 {
                count = 1;
                let cid = arg0 as usize;
                if cid >= i {
                    return Err(format!(
                        "EVBD node {i}: non-topological child reference {cid} >= {i}"
                    ));
                }
            } else if arity_raw == 2 {
                count = 2;
                let c0 = arg0 as usize;
                let c1 = arg1 as usize;
                if c0 >= i || c1 >= i {
                    return Err(format!(
                        "EVBD node {i}: non-topological child reference ({c0}, {c1}) >= {i}"
                    ));
                }
            } else {
                return Err(format!("EVBD node {i}: non-leaf op {op} has arity 0"));
            }

            // Per-opcode arity & indexed parameter validation.
            let arity_ok = match op {
                OP_NOT | OP_BNEG | OP_BNOT | OP_EXTRACT | OP_ZERO_EXT | OP_SIGN_EXT
                | OP_ROTATE_LEFT | OP_ROTATE_RIGHT | OP_REPEAT | OP_BREDOR | OP_BREDAND => {
                    count == 1
                }
                OP_ITE | OP_STORE => count == 3,
                OP_BUDIV | OP_BUREM | OP_BSDIV | OP_BSREM | OP_BSMOD | OP_BNAND | OP_BNOR
                | OP_BXNOR | OP_BCOMP | OP_BSHL | OP_BLSHR | OP_BASHR | OP_ULT | OP_ULEQ
                | OP_UGT | OP_UGEQ | OP_SLT | OP_SLEQ | OP_SGT | OP_SGEQ | OP_SELECT
                | OP_EXT_ROTATE_LEFT | OP_EXT_ROTATE_RIGHT => count == 2,
                OP_EQ | OP_DISTINCT | OP_XOR | OP_IMPLIES | OP_CONCAT => count >= 2,
                OP_AND | OP_OR | OP_BADD | OP_BSUB | OP_BMUL | OP_BAND | OP_BOR | OP_BXOR
                | OP_UF_APP => count >= 1,
                _ => false,
            };
            if !arity_ok {
                return Err(format!(
                    "EVBD node {i}: invalid arity {count} for opcode {op}"
                ));
            }
            if op == OP_EXTRACT {
                let hi = (arg1 >> 16) as usize;
                let lo = (arg1 & 0xFFFF) as usize;
                let child_base = (arg0 as usize) * NODE_SIZE;
                let child_sk = nodes_sec[child_base + 1] >> 6;
                let child_w = read_u16(nodes_sec, child_base + 2) as usize;
                if child_sk != SORT_BV || hi < lo || hi >= child_w || hi - lo + 1 != width {
                    return Err(format!(
                        "EVBD node {i}: extract [{hi}:{lo}] invalid for child width {child_w} and node width {width}"
                    ));
                }
            } else if matches!(op, OP_ZERO_EXT | OP_SIGN_EXT) {
                let child_base = (arg0 as usize) * NODE_SIZE;
                let child_sk = nodes_sec[child_base + 1] >> 6;
                let child_w = read_u16(nodes_sec, child_base + 2) as usize;
                if child_sk != SORT_BV || child_w.checked_add(arg1 as usize) != Some(width) {
                    return Err(format!(
                        "EVBD node {i}: extend({arg1}) invalid for child width {child_w} and node width {width}"
                    ));
                }
            } else if op == OP_REPEAT && arg1 == 0 {
                return Err(format!("EVBD node {i}: OP_REPEAT count must be >= 1"));
            }
        }
    }

    // Validate Roots Table (every root must be in bounds and have Bool sort).
    let mut roots = Vec::with_capacity(num_roots);
    for r in 0..num_roots {
        let rid = read_u32(roots_sec, r * 4) as usize;
        if rid >= num_nodes {
            return Err(format!(
                "EVBD root {r} node id {rid} out of bounds (num_nodes={num_nodes})"
            ));
        }
        let root_sk = nodes_sec[rid * NODE_SIZE + 1] >> 6;
        if root_sk != SORT_BOOL {
            return Err(format!(
                "EVBD root {r} (node {rid}) must have Bool sort, got sort_kind={root_sk}"
            ));
        }
        roots.push(rid);
    }

    Ok(ParsedEvbd {
        flags,
        num_nodes,
        nodes_sec,
        args_sec,
        const_sec,
        roots,
        symbols,
    })
}

// ---------------------------------------------------------------------------
// Pre-passes: Backward COI Liveness + Feature Scan + Precondition Bounds
// ---------------------------------------------------------------------------

fn compute_evbd_liveness_and_features(dag: &ParsedEvbd<'_>) -> (Vec<bool>, bool, bool) {
    let mut live = vec![false; dag.num_nodes];
    for &r in &dag.roots {
        live[r] = true;
    }
    let mut has_bvmul = false;
    let mut has_array = (dag.flags & FLAG_HAS_ARRAYS) != 0;
    let mut children = Vec::with_capacity(8);

    for i in (0..dag.num_nodes).rev() {
        if !live[i] {
            continue;
        }
        let n = dag.node(i);
        if n.op == OP_BMUL {
            has_bvmul = true;
        }
        if n.sort_kind == SORT_ARRAY || matches!(n.op, OP_SELECT | OP_STORE) {
            has_array = true;
        }
        dag.fill_children(n, &mut children);
        for &cid in &children {
            live[cid] = true;
        }
    }
    (live, has_bvmul, has_array)
}

/// Extract exact unsigned intervals `[lo, hi]` for declared `BitVec(w <= 256)` symbols from
/// top-level `roots` (walking through `OP_AND` conjuncts).
/// Returns `(var_bounds, contributing_cmp_node_ids, contradictory_bounds)`.
fn extract_evbd_var_bounds(
    dag: &ParsedEvbd<'_>,
) -> (HashMap<String, UInterval>, HashSet<usize>, bool) {
    let mut bounds: HashMap<String, UInterval> = HashMap::new();
    let mut contributing: HashSet<usize> = HashSet::new();
    let mut unsat = false;
    let mut stack: Vec<usize> = dag.roots.clone();
    let mut seen: HashSet<usize> = HashSet::new();
    let mut children = Vec::with_capacity(8);

    while let Some(nid) = stack.pop() {
        if !seen.insert(nid) {
            continue;
        }
        let n = dag.node(nid);
        if n.op == OP_AND {
            dag.fill_children(n, &mut children);
            for &c in &children {
                stack.push(c);
            }
            continue;
        }
        if !matches!(n.op, OP_ULEQ | OP_ULT | OP_UGEQ | OP_UGT | OP_EQ) {
            continue;
        }
        dag.fill_children(n, &mut children);
        if children.len() != 2 {
            continue;
        }
        let c0 = children[0];
        let c1 = children[1];
        let n0 = dag.node(c0);
        let n1 = dag.node(c1);

        let (sym_name, vw, cval, cw, swapped) = if n0.op == OP_SYM && n0.sort_kind == SORT_BV {
            if let Some((cv, cw)) = dag.node_const_u256(c1) {
                (dag.symbols[n0.arg0 as usize], n0.width as usize, cv, cw, false)
            } else {
                continue;
            }
        } else if n1.op == OP_SYM && n1.sort_kind == SORT_BV {
            if let Some((cv, cw)) = dag.node_const_u256(c0) {
                (dag.symbols[n1.arg0 as usize], n1.width as usize, cv, cw, true)
            } else {
                continue;
            }
        } else {
            continue;
        };
        if vw != cw || vw == 0 || vw > 256 {
            continue;
        }
        let mask = U256::mask(vw);
        let eff_op = match (n.op, swapped) {
            (OP_ULEQ, true) => OP_UGEQ,
            (OP_ULT, true) => OP_UGT,
            (OP_UGEQ, true) => OP_ULEQ,
            (OP_UGT, true) => OP_ULT,
            (other, _) => other,
        };
        let iv = bounds
            .entry(sym_name.to_string())
            .or_insert_with(|| UInterval::full(vw));
        contributing.insert(nid);
        match eff_op {
            OP_EQ => {
                if cval < iv.lo || cval > iv.hi {
                    unsat = true;
                } else {
                    iv.lo = cval;
                    iv.hi = cval;
                }
            }
            OP_ULEQ => {
                iv.hi = iv.hi.min(cval);
                if iv.lo > iv.hi {
                    unsat = true;
                }
            }
            OP_ULT => {
                if cval.is_zero() {
                    unsat = true;
                } else {
                    iv.hi = iv.hi.min(cval.wrapping_sub(U256::ONE));
                    if iv.lo > iv.hi {
                        unsat = true;
                    }
                }
            }
            OP_UGEQ => {
                iv.lo = iv.lo.max(cval);
                if iv.lo > iv.hi {
                    unsat = true;
                }
            }
            OP_UGT => {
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

    (bounds, contributing, unsat)
}

// ---------------------------------------------------------------------------
// Direct EVBD v1 -> Smt2Ctx Lowering & Solving
// ---------------------------------------------------------------------------

/// Solve an `EVBD` v1 binary slab with default cut-plan options and automatic COI threading.
pub fn solve_evbd(
    slab: &[u8],
    timeout_ms: u64,
    produce_model: bool,
    enable_fraig: bool,
) -> Result<Smt2SolveResult, String> {
    solve_evbd_with_options(
        slab,
        timeout_ms,
        produce_model,
        enable_fraig,
        false,
        0,
        CutPlanOptions::default(),
    )
}

/// Solve an `EVBD` v1 binary slab directly via `Smt2Ctx` with full Track C optimizations,
/// optional FRAIG sweeping, untrusted cut-lemma / `cut_plan` emission, and COI threading.
pub fn solve_evbd_with_options(
    slab: &[u8],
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

    let dag = parse_evbd(slab)?;
    let (live, has_bvmul, has_array) = compute_evbd_liveness_and_features(&dag);
    let (var_bounds, bound_cmp_nodes, bounds_unsat) = extract_evbd_var_bounds(&dag);

    let mut ctx = Smt2Ctx::new();
    ctx.var_bounds = var_bounds;
    // Mirror `smt2_parser.rs` Track B ring-gating heuristic (~100 KB SMT2 ~= 1,500 DAG nodes).
    ctx.enable_ring =
        !(dag.num_nodes >= 1_500 && !has_bvmul && !has_array && ctx.var_bounds.is_empty());
    ctx.enable_word_cuts = has_bvmul;
    ctx.word_cut_deadline = deadline;

    if bounds_unsat {
        // Still validate/count nothing further needed because the slab is already fully validated.
        return Ok(Smt2SolveResult {
            status: SolveStatus::Unsat,
            elapsed_us: t0.elapsed().as_micros(),
            model: std::collections::BTreeMap::new(),
            fraig_merges: 0,
            fraig_const_merges: 0,
            fraig_sat_checks: 0,
            aig_nodes: ctx.solver.circuit.num_nodes(),
            dead_defs_sliced: 0,
            cuts: Vec::new(),
            cut_plan: Vec::new(),
            cut_plan_capped: false,
            reason: None,
        });
    }

    // Canonical SSA prefix for `emit_cuts` (identical to `evis_accel::bindag::decode_to_smt2`).
    let mut ssa_prefix = String::new();
    if emit_cuts {
        ssa_prefix.push('t');
        while dag.symbols.iter().any(|name| {
            name.len() > ssa_prefix.len()
                && name.starts_with(ssa_prefix.as_str())
                && name.as_bytes()[ssa_prefix.len()..]
                    .iter()
                    .all(u8::is_ascii_digit)
        }) {
            ssa_prefix.push('_');
        }
    }

    let mut terms: Vec<Option<TermVal>> = vec![None; dag.num_nodes];
    let mut node_def_names: Vec<Option<String>> = if emit_cuts {
        vec![None; dag.num_nodes]
    } else {
        Vec::new()
    };
    let root_set: HashSet<usize> = if emit_cuts {
        dag.roots.iter().copied().collect()
    } else {
        HashSet::new()
    };
    let mut named_defs: Vec<NamedDef> = Vec::new();
    let mut made_defs = 0u32;
    let mut dead_defs_sliced = 0usize;
    let mut sym_vars: HashMap<usize, (DeclSort, TermVal)> = HashMap::new();
    let mut uf_sigs: HashMap<usize, UfSig> = HashMap::new();
    let mut child_ids: Vec<usize> = Vec::with_capacity(8);

    for i in 0..dag.num_nodes {
        if (i & 255) == 0 {
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    return Ok(Smt2SolveResult {
                        status: SolveStatus::Unknown,
                        elapsed_us: t0.elapsed().as_micros(),
                        model: std::collections::BTreeMap::new(),
                        fraig_merges: ctx.word_cut_merges,
                        fraig_const_merges: 0,
                        fraig_sat_checks: ctx.word_cut_checks,
                        aig_nodes: ctx.solver.circuit.num_nodes(),
                        dead_defs_sliced,
                        cuts: Vec::new(),
                        cut_plan: Vec::new(),
                        cut_plan_capped: false,
                        reason: Some("timeout during EVBD lowering".to_string()),
                    });
                }
            }
        }

        let n = dag.node(i);
        if !live[i] {
            // Preserve declared symbols in `ctx.declared` for exact SAT model parity with SMT-LIB2.
            if n.op == OP_SYM {
                let sid = n.arg0 as usize;
                let sort = dag.node_decl_sort(n)?;
                if let Some((prev_sort, _)) = sym_vars.get(&sid) {
                    if *prev_sort != sort {
                        return Err(format!(
                            "EVBD node {i}: symbol '{}' redeclared with conflicting sort",
                            dag.symbols[sid]
                        ));
                    }
                } else {
                    let name = dag.symbols[sid];
                    let val = ctx.declare_var_direct(name, sort.clone());
                    sym_vars.insert(sid, (sort, val));
                }
            } else if n.op > OP_BNUM_WIDE {
                dead_defs_sliced += 1;
            }
            continue;
        }

        let prev_bypass = ctx.bypass_interval_cmp;
        if bound_cmp_nodes.contains(&i) {
            ctx.bypass_interval_cmp = true;
        }

        let lowered = lower_evbd_node(
            &dag,
            n,
            &terms,
            &mut ctx,
            &mut sym_vars,
            &mut uf_sigs,
            &mut child_ids,
        );
        ctx.bypass_interval_cmp = prev_bypass;

        let val = match lowered {
            Ok(v) => v,
            Err(LowerError::Unsupported(u)) => {
                return Ok(unsupported_result(t0, &ctx, dead_defs_sliced, u.0));
            }
            Err(LowerError::Parse(e)) => {
                return Err(format!("EVBD node {i} (op {}): {e}", n.op));
            }
        };

        // Fail-closed sort & width parity check against `NodeRec[i]`.
        verify_node_val_matches(i, n, &val)?;

        if n.op > OP_BNUM_WIDE {
            if ctx.enable_word_cuts {
                if let TermVal::Bv(ref bv) = val {
                    ctx.register_word_candidate(bv);
                }
            }
            if emit_cuts {
                let def_name = format!("{ssa_prefix}{made_defs}");
                made_defs += 1;
                if !root_set.contains(&i) && !matches!(val, TermVal::Array(_)) && !val.is_const() {
                    let width = match n.sort_kind {
                        SORT_BOOL => 0,
                        SORT_BV => n.width as usize,
                        _ => 0,
                    };
                    let def_order = named_defs.len();
                    named_defs.push(NamedDef {
                        name: def_name.clone(),
                        def_order,
                        width,
                        val: val.clone(),
                    });
                }
                node_def_names[i] = Some(def_name);
            }
        }
        terms[i] = Some(val);
    }

    for &rid in &dag.roots {
        let sig = terms[rid]
            .as_ref()
            .ok_or_else(|| format!("EVBD root node {rid} was not lowered"))?
            .as_bool()?;
        ctx.assertions.push(sig);
    }

    // Bounded QF_ABV / QF_UFBV / QF_AUFBV lazy CEGAR Ackermannization path.
    if ctx.has_congruence_pairs() {
        let status = ctx.solve_with_lazy_ackermann(deadline);
        let aig_nodes = ctx.solver.circuit.num_nodes();
        let model = if produce_model && status == SolveStatus::Sat {
            ctx.extract_model_from_sat()
        } else {
            std::collections::BTreeMap::new()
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
        std::collections::BTreeMap::new()
    };

    let (cuts, cut_plan, cut_plan_capped) = if emit_cuts
        && res.status == SolveStatus::Unsat
        && named_defs.len() >= 2
        && ctx.ack_sites.is_empty()
    {
        let top_goal_pairs = collect_evbd_top_distinct_pairs(&dag, &node_def_names);
        let c = discover_cut_lemmas(&ctx.solver.circuit, &named_defs, &top_goal_pairs);
        let (plan, capped) = build_evbd_cut_plan(&dag, &live, &node_def_names, &c, cut_opts);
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

fn verify_node_val_matches(idx: usize, n: NodeView, val: &TermVal) -> Result<(), String> {
    match (n.sort_kind, val) {
        (SORT_BOOL, TermVal::Bool(_)) => Ok(()),
        (SORT_BV, TermVal::Bv(bv)) if bv.width() == n.width as usize => Ok(()),
        (SORT_BV, TermVal::Bv(bv)) => Err(format!(
            "EVBD node {idx}: width mismatch (header={}, lowered={})",
            n.width,
            bv.width()
        )),
        (SORT_ARRAY, TermVal::Array(arr))
            if arr.key_width() == n.width as usize
                && !arr.val_spec().0
                && arr.val_spec().1 == n.arg1 as usize =>
        {
            Ok(())
        }
        _ => Err(format!(
            "EVBD node {idx}: lowered sort mismatch for sort_kind={}",
            n.sort_kind
        )),
    }
}

fn lower_evbd_node(
    dag: &ParsedEvbd<'_>,
    n: NodeView,
    terms: &[Option<TermVal>],
    ctx: &mut Smt2Ctx,
    sym_vars: &mut HashMap<usize, (DeclSort, TermVal)>,
    uf_sigs: &mut HashMap<usize, UfSig>,
    child_ids: &mut Vec<usize>,
) -> Result<TermVal, LowerError> {
    match n.op {
        OP_TRUE => Ok(TermVal::Bool(Signal::TRUE)),
        OP_FALSE => Ok(TermVal::Bool(Signal::FALSE)),
        OP_SYM => {
            let sid = n.arg0 as usize;
            let sort = dag.node_decl_sort(n)?;
            if let Some((prev_sort, val)) = sym_vars.get(&sid) {
                if *prev_sort != sort {
                    return Err(LowerError::Parse(format!(
                        "symbol '{}' redeclared with conflicting sort",
                        dag.symbols[sid]
                    )));
                }
                return Ok(val.clone());
            }
            let name = dag.symbols[sid];
            let val = ctx.declare_var_direct(name, sort.clone());
            sym_vars.insert(sid, (sort, val.clone()));
            Ok(val)
        }
        OP_BNUM => {
            let v = (n.arg0 as u64) | ((n.arg1 as u64) << 32);
            Ok(TermVal::Bv(Bv::constant(v, n.width as usize)))
        }
        OP_BNUM_WIDE => {
            let off = n.arg0 as usize;
            let len = n.arg1 as usize;
            Ok(TermVal::Bv(Bv::from_le_bytes(
                &dag.const_sec[off..off + len],
                n.width as usize,
            )))
        }
        _ => {
            dag.fill_children(n, child_ids);
            let get = |cid: usize| -> Result<&TermVal, LowerError> {
                terms[cid]
                    .as_ref()
                    .ok_or_else(|| LowerError::Parse(format!("missing lowered child {cid}")))
            };
            match n.op {
                // --- Boolean ops ---
                OP_NOT => Ok(TermVal::Bool(get(child_ids[0])?.as_bool()?.inv())),
                OP_AND => {
                    let mut acc = get(child_ids[0])?.as_bool()?;
                    for &cid in &child_ids[1..] {
                        let s = get(cid)?.as_bool()?;
                        acc = ctx.solver.circuit.and(acc, s);
                    }
                    Ok(TermVal::Bool(acc))
                }
                OP_OR => {
                    let mut acc = get(child_ids[0])?.as_bool()?;
                    for &cid in &child_ids[1..] {
                        let s = get(cid)?.as_bool()?;
                        acc = ctx.solver.circuit.or(acc, s);
                    }
                    Ok(TermVal::Bool(acc))
                }
                OP_XOR => {
                    let mut acc = get(child_ids[0])?.as_bool()?;
                    for &cid in &child_ids[1..] {
                        let s = get(cid)?.as_bool()?;
                        acc = ctx.solver.circuit.xor(acc, s);
                    }
                    Ok(TermVal::Bool(acc))
                }
                OP_IMPLIES => {
                    let mut acc = get(*child_ids.last().unwrap())?.as_bool()?;
                    for &cid in child_ids[..child_ids.len() - 1].iter().rev() {
                        let s = get(cid)?.as_bool()?;
                        acc = ctx.solver.circuit.or(s.inv(), acc);
                    }
                    Ok(TermVal::Bool(acc))
                }
                OP_EQ => {
                    let mut acc = Signal::TRUE;
                    for pair in child_ids.windows(2) {
                        let eq = ctx.terms_eq(get(pair[0])?, get(pair[1])?)?;
                        acc = ctx.solver.circuit.and(acc, eq);
                    }
                    Ok(TermVal::Bool(acc))
                }
                OP_DISTINCT => {
                    let mut acc = Signal::TRUE;
                    for a_idx in 0..child_ids.len() {
                        for b_idx in (a_idx + 1)..child_ids.len() {
                            let ne = ctx.terms_eq(get(child_ids[a_idx])?, get(child_ids[b_idx])?)?.inv();
                            acc = ctx.solver.circuit.and(acc, ne);
                        }
                    }
                    Ok(TermVal::Bool(acc))
                }
                OP_ITE => {
                    let c = get(child_ids[0])?.as_bool()?;
                    let t = get(child_ids[1])?;
                    let e = get(child_ids[2])?;
                    ctx.ite_term_val(c, t, e)
                }

                // --- Unary BV ops ---
                OP_BNEG => Ok(ctx.apply_bvneg(get(child_ids[0])?.as_bv()?)),
                OP_BNOT => Ok(ctx.apply_bvnot(get(child_ids[0])?.as_bv()?)),
                OP_BREDOR => Ok(TermVal::Bv(ctx.solver.bv_redor(get(child_ids[0])?.as_bv()?))),
                OP_BREDAND => Ok(TermVal::Bv(ctx.solver.bv_redand(get(child_ids[0])?.as_bv()?))),

                // --- Indexed unary BV ops ---
                OP_EXTRACT => {
                    let hi = (n.arg1 >> 16) as usize;
                    let lo = (n.arg1 & 0xFFFF) as usize;
                    ctx.apply_extract(get(child_ids[0])?.as_bv()?, hi, lo)
                }
                OP_ZERO_EXT => Ok(ctx.apply_zero_extend(get(child_ids[0])?.as_bv()?, n.arg1 as usize)),
                OP_SIGN_EXT => Ok(ctx.apply_sign_extend(get(child_ids[0])?.as_bv()?, n.arg1 as usize)),
                OP_ROTATE_LEFT => Ok(TermVal::Bv(
                    get(child_ids[0])?.as_bv()?.rotate_left(n.arg1 as usize),
                )),
                OP_ROTATE_RIGHT => Ok(TermVal::Bv(
                    get(child_ids[0])?.as_bv()?.rotate_right(n.arg1 as usize),
                )),
                OP_REPEAT => {
                    let bv = get(child_ids[0])?.as_bv()?;
                    let k = n.arg1 as usize;
                    if bv.width().checked_mul(k) != Some(n.width as usize) {
                        return Err(LowerError::Parse(format!(
                            "repeat({k}) width mismatch: {} * {k} != {}",
                            bv.width(),
                            n.width
                        )));
                    }
                    Ok(TermVal::Bv(bv.repeat(k)))
                }

                // --- Associative / N-ary BV ops ---
                OP_BADD => {
                    let mut acc = get(child_ids[0])?.as_bv()?.clone();
                    for &cid in &child_ids[1..] {
                        acc = ctx.apply_bvadd_step(&acc, get(cid)?.as_bv()?)?;
                    }
                    Ok(TermVal::Bv(acc))
                }
                OP_BSUB => {
                    let mut acc = get(child_ids[0])?.as_bv()?.clone();
                    for &cid in &child_ids[1..] {
                        acc = ctx.apply_bvsub_step(&acc, get(cid)?.as_bv()?)?;
                    }
                    Ok(TermVal::Bv(acc))
                }
                OP_BMUL => {
                    if child_ids.len() == 1 {
                        return Ok(TermVal::Bv(get(child_ids[0])?.as_bv()?.clone()));
                    }
                    let mut acc = ctx.apply_bvmul_first(get(child_ids[0])?.as_bv()?);
                    for &cid in &child_ids[1..] {
                        acc = ctx.apply_bvmul_step(&acc, get(cid)?.as_bv()?)?;
                    }
                    Ok(TermVal::Bv(acc))
                }
                OP_BAND => {
                    let mut acc = get(child_ids[0])?.as_bv()?.clone();
                    for &cid in &child_ids[1..] {
                        acc = ctx.apply_bvand_step(&acc, get(cid)?.as_bv()?)?;
                    }
                    Ok(TermVal::Bv(acc))
                }
                OP_BOR => {
                    let mut acc = get(child_ids[0])?.as_bv()?.clone();
                    for &cid in &child_ids[1..] {
                        acc = ctx.apply_bvor_step(&acc, get(cid)?.as_bv()?)?;
                    }
                    Ok(TermVal::Bv(acc))
                }
                OP_BXOR => {
                    let mut acc = get(child_ids[0])?.as_bv()?.clone();
                    for &cid in &child_ids[1..] {
                        let rb = get(cid)?.as_bv()?;
                        if acc.width() != rb.width() {
                            return Err(LowerError::Parse("BV operand width mismatch".to_string()));
                        }
                        acc = ctx.solver.bv_xor(&acc, rb);
                    }
                    Ok(TermVal::Bv(acc))
                }
                OP_CONCAT => {
                    let mut acc = get(child_ids[0])?.as_bv()?.clone();
                    for &cid in &child_ids[1..] {
                        acc = ctx.apply_concat_step(&acc, get(cid)?.as_bv()?);
                    }
                    Ok(TermVal::Bv(acc))
                }

                // --- Binary BV ops ---
                OP_BUDIV => ctx.apply_udiv_or_urem(
                    get(child_ids[0])?.as_bv()?,
                    get(child_ids[1])?.as_bv()?,
                    true,
                ),
                OP_BUREM => ctx.apply_udiv_or_urem(
                    get(child_ids[0])?.as_bv()?,
                    get(child_ids[1])?.as_bv()?,
                    false,
                ),
                OP_BSDIV => ctx.apply_sdiv_or_srem(
                    get(child_ids[0])?.as_bv()?,
                    get(child_ids[1])?.as_bv()?,
                    true,
                ),
                OP_BSREM => ctx.apply_sdiv_or_srem(
                    get(child_ids[0])?.as_bv()?,
                    get(child_ids[1])?.as_bv()?,
                    false,
                ),
                OP_BSMOD => {
                    let a = get(child_ids[0])?.as_bv()?;
                    let b = get(child_ids[1])?.as_bv()?;
                    if a.width() != b.width() {
                        return Err(LowerError::Parse("BV operand width mismatch".to_string()));
                    }
                    Ok(TermVal::Bv(ctx.solver.bv_smod(a, b)))
                }
                OP_BNAND => {
                    let a = get(child_ids[0])?.as_bv()?;
                    let b = get(child_ids[1])?.as_bv()?;
                    if a.width() != b.width() {
                        return Err(LowerError::Parse("BV operand width mismatch".to_string()));
                    }
                    Ok(TermVal::Bv(ctx.solver.bv_and(a, b).bit_not()))
                }
                OP_BNOR => {
                    let a = get(child_ids[0])?.as_bv()?;
                    let b = get(child_ids[1])?.as_bv()?;
                    if a.width() != b.width() {
                        return Err(LowerError::Parse("BV operand width mismatch".to_string()));
                    }
                    Ok(TermVal::Bv(ctx.solver.bv_or(a, b).bit_not()))
                }
                OP_BXNOR => {
                    let a = get(child_ids[0])?.as_bv()?;
                    let b = get(child_ids[1])?.as_bv()?;
                    if a.width() != b.width() {
                        return Err(LowerError::Parse("BV operand width mismatch".to_string()));
                    }
                    Ok(TermVal::Bv(ctx.solver.bv_xor(a, b).bit_not()))
                }
                OP_BCOMP => {
                    let a = get(child_ids[0])?;
                    let b = get(child_ids[1])?;
                    let _ = a.as_bv()?;
                    let _ = b.as_bv()?;
                    let eq = ctx.terms_eq(a, b)?;
                    Ok(TermVal::Bv(Bv { bits: vec![eq] }))
                }
                OP_BSHL => ctx.apply_bvshl(
                    get(child_ids[0])?.as_bv()?,
                    get(child_ids[1])?.as_bv()?,
                ),
                OP_BLSHR => ctx.apply_bvlshr(
                    get(child_ids[0])?.as_bv()?,
                    get(child_ids[1])?.as_bv()?,
                ),
                OP_BASHR => ctx.apply_bvashr(
                    get(child_ids[0])?.as_bv()?,
                    get(child_ids[1])?.as_bv()?,
                ),
                OP_EXT_ROTATE_LEFT => {
                    let a = get(child_ids[0])?.as_bv()?;
                    let b = get(child_ids[1])?.as_bv()?;
                    if a.width() != b.width() {
                        return Err(LowerError::Parse("BV operand width mismatch".to_string()));
                    }
                    Ok(TermVal::Bv(ctx.solver.bv_ext_rotate_left(a, b)))
                }
                OP_EXT_ROTATE_RIGHT => {
                    let a = get(child_ids[0])?.as_bv()?;
                    let b = get(child_ids[1])?.as_bv()?;
                    if a.width() != b.width() {
                        return Err(LowerError::Parse("BV operand width mismatch".to_string()));
                    }
                    Ok(TermVal::Bv(ctx.solver.bv_ext_rotate_right(a, b)))
                }

                // --- BV comparisons ---
                OP_ULT => ctx.apply_cmp_unsigned(
                    get(child_ids[0])?.as_bv()?,
                    get(child_ids[1])?.as_bv()?,
                    UnsignedCmp::Ult,
                ),
                OP_ULEQ => ctx.apply_cmp_unsigned(
                    get(child_ids[0])?.as_bv()?,
                    get(child_ids[1])?.as_bv()?,
                    UnsignedCmp::Ule,
                ),
                OP_UGT => ctx.apply_cmp_unsigned(
                    get(child_ids[0])?.as_bv()?,
                    get(child_ids[1])?.as_bv()?,
                    UnsignedCmp::Ugt,
                ),
                OP_UGEQ => ctx.apply_cmp_unsigned(
                    get(child_ids[0])?.as_bv()?,
                    get(child_ids[1])?.as_bv()?,
                    UnsignedCmp::Uge,
                ),
                OP_SLT => {
                    let a = get(child_ids[0])?.as_bv()?;
                    let b = get(child_ids[1])?.as_bv()?;
                    if a.width() != b.width() {
                        return Err(LowerError::Parse("BV comparison width mismatch".to_string()));
                    }
                    Ok(TermVal::Bool(ctx.solver.bv_slt(a, b)))
                }
                OP_SLEQ => {
                    let a = get(child_ids[0])?.as_bv()?;
                    let b = get(child_ids[1])?.as_bv()?;
                    if a.width() != b.width() {
                        return Err(LowerError::Parse("BV comparison width mismatch".to_string()));
                    }
                    Ok(TermVal::Bool(ctx.solver.bv_sle(a, b)))
                }
                OP_SGT => {
                    let a = get(child_ids[0])?.as_bv()?;
                    let b = get(child_ids[1])?.as_bv()?;
                    if a.width() != b.width() {
                        return Err(LowerError::Parse("BV comparison width mismatch".to_string()));
                    }
                    Ok(TermVal::Bool(ctx.solver.bv_sgt(a, b)))
                }
                OP_SGEQ => {
                    let a = get(child_ids[0])?.as_bv()?;
                    let b = get(child_ids[1])?.as_bv()?;
                    if a.width() != b.width() {
                        return Err(LowerError::Parse("BV comparison width mismatch".to_string()));
                    }
                    Ok(TermVal::Bool(ctx.solver.bv_sge(a, b)))
                }

                // --- Arrays ---
                OP_SELECT => {
                    let arr = get(child_ids[0])?.as_array()?.clone();
                    let idx = get(child_ids[1])?.as_bv()?.clone();
                    ctx.apply_select(&arr, &idx)
                }
                OP_STORE => {
                    let arr = get(child_ids[0])?.as_array()?.clone();
                    let idx = get(child_ids[1])?.as_bv()?.clone();
                    let val = get(child_ids[2])?.clone();
                    ctx.apply_store(arr, idx, val)
                }

                // --- Uninterpreted Functions (QF_UFBV / QF_AUFBV) ---
                OP_UF_APP => {
                    let sid = n.arg1 as usize;
                    let ret_sort = match n.sort_kind {
                        SORT_BOOL => DeclSort::Bool,
                        SORT_BV => DeclSort::BitVec(n.width as usize),
                        SORT_ARRAY => {
                            return Err(LowerError::Unsupported(UnsupportedTheory(
                                "array-returning UF not supported".to_string(),
                            )));
                        }
                        _ => return Err(LowerError::Parse("invalid UF return sort".to_string())),
                    };
                    let mut arg_sorts = Vec::with_capacity(child_ids.len());
                    let mut lowered_args = Vec::with_capacity(child_ids.len());
                    for &cid in child_ids.iter() {
                        let cv = get(cid)?;
                        match cv {
                            TermVal::Bool(_) => arg_sorts.push(DeclSort::Bool),
                            TermVal::Bv(bv) => arg_sorts.push(DeclSort::BitVec(bv.width())),
                            TermVal::Array(_) => {
                                return Err(LowerError::Unsupported(UnsupportedTheory(format!(
                                    "UF '{}' with Array argument sort not supported",
                                    dag.symbols[sid]
                                ))));
                            }
                        }
                        lowered_args.push(cv.clone());
                    }
                    let uf_id = if let Some(sig) = uf_sigs.get(&sid) {
                        if sig.arg_sorts != arg_sorts || sig.ret_sort != ret_sort {
                            return Err(LowerError::Parse(format!(
                                "inconsistent UF signature for '{}'",
                                dag.symbols[sid]
                            )));
                        }
                        sig.id
                    } else {
                        let id = ctx.next_uf_id;
                        ctx.next_uf_id += 1;
                        uf_sigs.insert(
                            sid,
                            UfSig {
                                id,
                                arg_sorts,
                                ret_sort: ret_sort.clone(),
                            },
                        );
                        id
                    };
                    ctx.ackermann_apply((true, uf_id), lowered_args, ret_sort)
                }

                _ => Err(LowerError::Parse(format!("unknown opcode {}", n.op))),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Zero-Parse Cut-Plan Builder for EVBD (`emit_cuts = true`)
// ---------------------------------------------------------------------------

fn collect_evbd_top_distinct_pairs<'a>(
    dag: &ParsedEvbd<'_>,
    node_def_names: &'a [Option<String>],
) -> HashSet<(&'a str, &'a str)> {
    let mut pairs = HashSet::new();
    let mut children = Vec::with_capacity(4);
    for &rid in &dag.roots {
        let rn = dag.node(rid);
        match rn.op {
            OP_DISTINCT => {
                dag.fill_children(rn, &mut children);
                if children.len() == 2 {
                    if let (Some(a), Some(b)) = (
                        node_def_names[children[0]].as_deref(),
                        node_def_names[children[1]].as_deref(),
                    ) {
                        pairs.insert((a, b));
                        pairs.insert((b, a));
                    }
                }
            }
            OP_NOT => {
                dag.fill_children(rn, &mut children);
                if children.len() == 1 {
                    let inner = dag.node(children[0]);
                    if inner.op == OP_EQ {
                        dag.fill_children(inner, &mut children);
                        if children.len() == 2 {
                            if let (Some(a), Some(b)) = (
                                node_def_names[children[0]].as_deref(),
                                node_def_names[children[1]].as_deref(),
                            ) {
                                pairs.insert((a, b));
                                pairs.insert((b, a));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    pairs
}

fn le_bytes_to_decimal(bytes: &[u8], width: usize) -> String {
    let num_words = width.div_ceil(64).max(1);
    let mut words = vec![0u64; num_words];
    for (i, &b) in bytes.iter().enumerate() {
        let widx = i / 8;
        if widx < words.len() {
            words[widx] |= (b as u64) << ((i % 8) * 8);
        }
    }
    // Mask top word if width is not a multiple of 64.
    let rem = width % 64;
    if rem != 0 {
        let last = width / 64;
        if last < words.len() {
            words[last] &= (1u64 << rem) - 1;
        }
    }
    if words.iter().all(|&w| w == 0) {
        return "0".to_string();
    }
    let mut digits = Vec::new();
    while words.iter().any(|&w| w != 0) {
        let mut r: u128 = 0;
        for w in words.iter_mut().rev() {
            let cur = (r << 64) | (*w as u128);
            *w = (cur / 10) as u64;
            r = cur % 10;
        }
        digits.push(b'0' + (r as u8));
    }
    digits.reverse();
    String::from_utf8(digits).unwrap()
}

fn evbd_sort_sexp(n: NodeView) -> OwnedSexp {
    match n.sort_kind {
        SORT_BOOL => OwnedSexp::Atom("Bool".to_string()),
        SORT_BV => OwnedSexp::List(vec![
            OwnedSexp::Atom("_".to_string()),
            OwnedSexp::Atom("BitVec".to_string()),
            OwnedSexp::Atom(n.width.to_string()),
        ]),
        _ => OwnedSexp::List(vec![
            OwnedSexp::Atom("Array".to_string()),
            OwnedSexp::List(vec![
                OwnedSexp::Atom("_".to_string()),
                OwnedSexp::Atom("BitVec".to_string()),
                OwnedSexp::Atom(n.width.to_string()),
            ]),
            OwnedSexp::List(vec![
                OwnedSexp::Atom("_".to_string()),
                OwnedSexp::Atom("BitVec".to_string()),
                OwnedSexp::Atom(n.arg1.to_string()),
            ]),
        ]),
    }
}

fn evbd_op_head_sexp(op: u8, param: u32) -> OwnedSexp {
    let simple: Option<&str> = match op {
        OP_EQ => Some("="),
        OP_DISTINCT => Some("distinct"),
        OP_ITE => Some("ite"),
        OP_AND => Some("and"),
        OP_OR => Some("or"),
        OP_XOR => Some("xor"),
        OP_NOT => Some("not"),
        OP_IMPLIES => Some("=>"),
        OP_BNEG => Some("bvneg"),
        OP_BNOT => Some("bvnot"),
        OP_BADD => Some("bvadd"),
        OP_BSUB => Some("bvsub"),
        OP_BMUL => Some("bvmul"),
        OP_BUDIV => Some("bvudiv"),
        OP_BUREM => Some("bvurem"),
        OP_BSDIV => Some("bvsdiv"),
        OP_BSREM => Some("bvsrem"),
        OP_BSMOD => Some("bvsmod"),
        OP_BAND => Some("bvand"),
        OP_BOR => Some("bvor"),
        OP_BXOR => Some("bvxor"),
        OP_BNAND => Some("bvnand"),
        OP_BNOR => Some("bvnor"),
        OP_BXNOR => Some("bvxnor"),
        OP_BCOMP => Some("bvcomp"),
        OP_BSHL => Some("bvshl"),
        OP_BLSHR => Some("bvlshr"),
        OP_BASHR => Some("bvashr"),
        OP_ULT => Some("bvult"),
        OP_ULEQ => Some("bvule"),
        OP_UGT => Some("bvugt"),
        OP_UGEQ => Some("bvuge"),
        OP_SLT => Some("bvslt"),
        OP_SLEQ => Some("bvsle"),
        OP_SGT => Some("bvsgt"),
        OP_SGEQ => Some("bvsge"),
        OP_CONCAT => Some("concat"),
        OP_BREDOR => Some("bvredor"),
        OP_BREDAND => Some("bvredand"),
        OP_EXT_ROTATE_LEFT => Some("ext_rotate_left"),
        OP_EXT_ROTATE_RIGHT => Some("ext_rotate_right"),
        OP_SELECT => Some("select"),
        OP_STORE => Some("store"),
        _ => None,
    };
    if let Some(s) = simple {
        return OwnedSexp::Atom(s.to_string());
    }
    match op {
        OP_EXTRACT => OwnedSexp::List(vec![
            OwnedSexp::Atom("_".to_string()),
            OwnedSexp::Atom("extract".to_string()),
            OwnedSexp::Atom((param >> 16).to_string()),
            OwnedSexp::Atom((param & 0xFFFF).to_string()),
        ]),
        OP_ZERO_EXT => OwnedSexp::List(vec![
            OwnedSexp::Atom("_".to_string()),
            OwnedSexp::Atom("zero_extend".to_string()),
            OwnedSexp::Atom(param.to_string()),
        ]),
        OP_SIGN_EXT => OwnedSexp::List(vec![
            OwnedSexp::Atom("_".to_string()),
            OwnedSexp::Atom("sign_extend".to_string()),
            OwnedSexp::Atom(param.to_string()),
        ]),
        OP_ROTATE_LEFT => OwnedSexp::List(vec![
            OwnedSexp::Atom("_".to_string()),
            OwnedSexp::Atom("rotate_left".to_string()),
            OwnedSexp::Atom(param.to_string()),
        ]),
        OP_ROTATE_RIGHT => OwnedSexp::List(vec![
            OwnedSexp::Atom("_".to_string()),
            OwnedSexp::Atom("rotate_right".to_string()),
            OwnedSexp::Atom(param.to_string()),
        ]),
        OP_REPEAT => OwnedSexp::List(vec![
            OwnedSexp::Atom("_".to_string()),
            OwnedSexp::Atom("repeat".to_string()),
            OwnedSexp::Atom(param.to_string()),
        ]),
        _ => OwnedSexp::Atom("unknown".to_string()),
    }
}

fn build_evbd_cut_plan(
    dag: &ParsedEvbd<'_>,
    live: &[bool],
    node_def_names: &[Option<String>],
    cuts: &[crate::smt2_parser::CutLemma],
    opts: CutPlanOptions,
) -> (Vec<String>, bool) {
    if cuts.is_empty() {
        return (Vec::new(), false);
    }
    if opts.hard_max_cut_steps == 1 {
        return (Vec::new(), true);
    }
    let mut decl_order: Vec<String> = Vec::new();
    let mut decl_cmds: HashMap<String, String> = HashMap::new();
    let macro_cmds: HashMap<String, (String, OwnedSexp)> = HashMap::new();
    let mut def_order: Vec<String> = Vec::new();
    let mut defs: HashMap<String, (OwnedSexp, OwnedSexp)> = HashMap::new();
    let mut leaf_sexps: Vec<Option<OwnedSexp>> = vec![None; dag.num_nodes];
    let mut children = Vec::with_capacity(8);

    for i in 0..dag.num_nodes {
        if !live[i] {
            continue;
        }
        let n = dag.node(i);
        match n.op {
            OP_TRUE => leaf_sexps[i] = Some(OwnedSexp::Atom("true".to_string())),
            OP_FALSE => leaf_sexps[i] = Some(OwnedSexp::Atom("false".to_string())),
            OP_BNUM => {
                let v = (n.arg0 as u64) | ((n.arg1 as u64) << 32);
                let masked = if n.width < 64 {
                    v & ((1u64 << n.width) - 1)
                } else {
                    v
                };
                leaf_sexps[i] = Some(OwnedSexp::List(vec![
                    OwnedSexp::Atom("_".to_string()),
                    OwnedSexp::Atom(format!("bv{masked}")),
                    OwnedSexp::Atom(n.width.to_string()),
                ]));
            }
            OP_BNUM_WIDE => {
                let off = n.arg0 as usize;
                let len = n.arg1 as usize;
                let dec = le_bytes_to_decimal(&dag.const_sec[off..off + len], n.width as usize);
                leaf_sexps[i] = Some(OwnedSexp::List(vec![
                    OwnedSexp::Atom("_".to_string()),
                    OwnedSexp::Atom(format!("bv{dec}")),
                    OwnedSexp::Atom(n.width.to_string()),
                ]));
            }
            OP_SYM => {
                let name = dag.symbols[n.arg0 as usize].to_string();
                let sort_sexp = evbd_sort_sexp(n);
                let decl = OwnedSexp::List(vec![
                    OwnedSexp::Atom("declare-fun".to_string()),
                    sym_to_owned_sexp(&name),
                    OwnedSexp::List(Vec::new()),
                    sort_sexp,
                ]);
                if !decl_cmds.contains_key(&name) {
                    decl_order.push(name.clone());
                    decl_cmds.insert(name.clone(), owned_sexp_to_smt2(&decl));
                }
                leaf_sexps[i] = Some(sym_to_owned_sexp(&name));
            }
            _ => {
                let Some(ref dname) = node_def_names[i] else {
                    continue;
                };
                dag.fill_children(n, &mut children);
                let mut items = Vec::with_capacity(children.len() + 1);
                if n.op == OP_UF_APP {
                    items.push(sym_to_owned_sexp(dag.symbols[n.arg1 as usize]));
                } else {
                    items.push(evbd_op_head_sexp(n.op, n.arg1));
                }
                for &cid in &children {
                    if let Some(ref ls) = leaf_sexps[cid] {
                        items.push(ls.clone());
                    } else if let Some(ref dn) = node_def_names[cid] {
                        items.push(sym_to_owned_sexp(dn));
                    }
                }
                def_order.push(dname.clone());
                defs.insert(dname.clone(), (evbd_sort_sexp(n), OwnedSexp::List(items)));
            }
        }
    }

    let mut pre_asserts: Vec<OwnedSexp> = Vec::new();
    let mut goal_asserts: Vec<OwnedSexp> = Vec::new();
    for &rid in &dag.roots {
        let expr = if let Some(ref ls) = leaf_sexps[rid] {
            ls.clone()
        } else if let Some(ref dn) = node_def_names[rid] {
            sym_to_owned_sexp(dn)
        } else {
            continue;
        };
        let rn = dag.node(rid);
        let is_goal = rn.op == OP_DISTINCT
            || (rn.op == OP_NOT && {
                dag.fill_children(rn, &mut children);
                children.len() == 1 && dag.node(children[0]).op == OP_EQ
            });
        if is_goal {
            goal_asserts.push(expr);
        } else {
            pre_asserts.push(expr);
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

// ---------------------------------------------------------------------------
// Zero-Dependency Base64 / Hex Decoders (for `--serve` `"cmd": "solve_bindag"`)
// ---------------------------------------------------------------------------

pub fn encode_base64(input: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = Vec::with_capacity(input.len().div_ceil(3) * 4);
    let (chunks, tail) = input.as_chunks::<3>();
    let encode = |[a, b, c]: [u8; 3]| {
        [
            TABLE[(a >> 2) as usize],
            TABLE[(((a & 3) << 4) | (b >> 4)) as usize],
            TABLE[(((b & 15) << 2) | (c >> 6)) as usize],
            TABLE[(c & 63) as usize],
        ]
    };
    for &chunk in chunks {
        out.extend_from_slice(&encode(chunk));
    }
    if !tail.is_empty() {
        let mut chunk = [0; 3];
        chunk[..tail.len()].copy_from_slice(tail);
        let mut last = encode(chunk);
        last[tail.len() + 1..].fill(b'=');
        out.extend_from_slice(&last);
    }
    String::from_utf8(out).expect("base64 is ASCII")
}

pub fn decode_base64(input: &str) -> Result<Vec<u8>, String> {
    let mut out = Vec::with_capacity((input.len() * 3) / 4);
    let mut buf = [0u8; 4];
    let mut count = 0usize;
    let mut pad = 0usize;

    for b in input.bytes() {
        if b.is_ascii_whitespace() {
            continue;
        }
        if pad > 0 && b != b'=' {
            return Err("unexpected data after base64 '=' padding".to_string());
        }
        let val = match b {
            b'A'..=b'Z' => b - b'A',
            b'a'..=b'z' => b - b'a' + 26,
            b'0'..=b'9' => b - b'0' + 52,
            b'+' | b'-' => 62,
            b'/' | b'_' => 63,
            b'=' => {
                pad += 1;
                0
            }
            _ => return Err(format!("invalid base64 byte {b:#04x}")),
        };
        buf[count] = val;
        count += 1;
        if count == 4 {
            if pad > 2 {
                return Err("too many '=' padding bytes in base64".to_string());
            }
            out.push((buf[0] << 2) | (buf[1] >> 4));
            if pad < 2 {
                out.push((buf[1] << 4) | (buf[2] >> 2));
            }
            if pad < 1 {
                out.push((buf[2] << 6) | buf[3]);
            }
            count = 0;
            if pad > 0 {
                break;
            }
        }
    }
    if count != 0 {
        return Err("truncated base64 input".to_string());
    }
    Ok(out)
}

pub fn decode_hex(input: &str) -> Result<Vec<u8>, String> {
    let s = input.trim();
    let s = s
        .strip_prefix("0x")
        .or_else(|| s.strip_prefix("0X"))
        .unwrap_or(s);
    if (s.len() & 1) != 0 {
        return Err("hex string must have even length".to_string());
    }
    let mut out = Vec::with_capacity(s.len() / 2);
    let bytes = s.as_bytes();
    let hex_val = |b: u8| -> Result<u8, String> {
        match b {
            b'0'..=b'9' => Ok(b - b'0'),
            b'a'..=b'f' => Ok(b - b'a' + 10),
            b'A'..=b'F' => Ok(b - b'A' + 10),
            _ => Err(format!("invalid hex character '{}'", b as char)),
        }
    };
    for pair in bytes.chunks_exact(2) {
        out.push((hex_val(pair[0])? << 4) | hex_val(pair[1])?);
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Zero-Copy Linux `mmap` + `SCM_RIGHTS` + `poll` FFI (Zero External Crates)
// ---------------------------------------------------------------------------

pub enum SlabBuf {
    #[cfg(target_os = "linux")]
    Mapped(MmapSlab),
    Owned(Vec<u8>),
}

impl SlabBuf {
    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        match self {
            #[cfg(target_os = "linux")]
            SlabBuf::Mapped(m) => m.as_slice(),
            SlabBuf::Owned(v) => v.as_slice(),
        }
    }
}

#[cfg(target_os = "linux")]
pub struct MmapSlab {
    ptr: *mut std::ffi::c_void,
    len: usize,
}

#[cfg(target_os = "linux")]
impl MmapSlab {
    fn as_slice(&self) -> &[u8] {
        unsafe { std::slice::from_raw_parts(self.ptr as *const u8, self.len) }
    }
}

#[cfg(target_os = "linux")]
impl Drop for MmapSlab {
    fn drop(&mut self) {
        if !self.ptr.is_null() && self.len > 0 {
            unsafe {
                munmap(self.ptr, self.len);
            }
        }
    }
}

#[cfg(target_os = "linux")]
mod linux_ipc {
    use super::{HEADER_SIZE, MAX_SLAB_BYTES, MmapSlab, REQ_FLAG_HAS_CUT_OPTS, SlabBuf};
    use crate::smt2_parser::CutPlanOptions;
    use std::ffi::{c_int, c_short, c_void};
    use std::os::fd::RawFd;

    pub const PROT_READ: c_int = 1;
    pub const MAP_PRIVATE: c_int = 2;
    pub const SOL_SOCKET: c_int = 1;
    pub const SCM_RIGHTS: c_int = 1;
    pub const MSG_CMSG_CLOEXEC: c_int = 0x4000_0000;
    pub const SEEK_SET: c_int = 0;
    pub const SEEK_CUR: c_int = 1;
    pub const SEEK_END: c_int = 2;
    pub const POLLIN: c_short = 0x0001;
    pub const POLLERR: c_short = 0x0008;
    pub const POLLHUP: c_short = 0x0010;
    pub const POLLNVAL: c_short = 0x0020;

    #[repr(C)]
    #[derive(Clone, Copy)]
    pub struct IoVec {
        pub iov_base: *mut c_void,
        pub iov_len: usize,
    }

    #[repr(C)]
    pub struct MsgHdr {
        pub msg_name: *mut c_void,
        pub msg_namelen: u32,
        pub msg_iov: *mut IoVec,
        pub msg_iovlen: usize,
        pub msg_control: *mut c_void,
        pub msg_controllen: usize,
        pub msg_flags: c_int,
    }

    #[repr(C)]
    pub struct CMsgHdr {
        pub cmsg_len: usize,
        pub cmsg_level: c_int,
        pub cmsg_type: c_int,
    }

    #[repr(C)]
    #[derive(Clone, Copy)]
    pub struct PollFd {
        pub fd: c_int,
        pub events: c_short,
        pub revents: c_short,
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct EvbdReqHdr {
        pub slab_bytes: u32,
        pub timeout_ms: u32,
        pub req_flags: u32,
        pub req_id: u32,
    }

    impl EvbdReqHdr {
        pub fn from_le_bytes(b: [u8; 16]) -> Self {
            Self {
                slab_bytes: u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
                timeout_ms: u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
                req_flags: u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
                req_id: u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
            }
        }
    }

    pub const MFD_CLOEXEC: u32 = 0x0001;
    pub const MSG_NOSIGNAL: c_int = 0x4000;

    unsafe extern "C" {
        pub fn mmap(
            addr: *mut c_void,
            length: usize,
            prot: c_int,
            flags: c_int,
            fd: c_int,
            offset: i64,
        ) -> *mut c_void;
        pub fn munmap(addr: *mut c_void, length: usize) -> c_int;
        pub fn recvmsg(sockfd: c_int, msg: *mut MsgHdr, flags: c_int) -> isize;
        pub fn sendmsg(sockfd: c_int, msg: *const MsgHdr, flags: c_int) -> isize;
        pub fn memfd_create(name: *const std::ffi::c_char, flags: u32) -> c_int;
        pub fn write(fd: c_int, buf: *const c_void, count: usize) -> isize;
        pub fn poll(fds: *mut PollFd, nfds: usize, timeout: c_int) -> c_int;
        pub fn lseek(fd: c_int, offset: i64, whence: c_int) -> i64;
        pub fn pread(fd: c_int, buf: *mut c_void, count: usize, offset: i64) -> isize;
        pub fn close(fd: c_int) -> c_int;
    }

    /// Safely `mmap` `exact_len` bytes (or full file length if `exact_len` is `None`) from `fd`
    /// after verifying the backing file length via `lseek(SEEK_END)` so `SIGBUS` is impossible.
    pub fn mmap_or_read_fd(fd: RawFd, exact_len: Option<usize>) -> Result<SlabBuf, String> {
        if fd < 0 {
            return Err("negative file descriptor".to_string());
        }
        let cur = unsafe { lseek(fd, 0, SEEK_CUR) };
        let file_size = unsafe { lseek(fd, 0, SEEK_END) };
        if cur >= 0 {
            unsafe {
                lseek(fd, cur, SEEK_SET);
            }
        }
        if file_size < 0 {
            return Err("fd is not seekable (expected regular file or memfd)".to_string());
        }
        let file_len = file_size as usize;
        let len = match exact_len {
            Some(want) => {
                if want < HEADER_SIZE || want > MAX_SLAB_BYTES {
                    return Err(format!("invalid EVBD slab_bytes {want}"));
                }
                if file_len < want {
                    return Err(format!(
                        "memfd/file size {file_len} smaller than declared slab_bytes {want}"
                    ));
                }
                want
            }
            None => {
                if file_len < HEADER_SIZE || file_len > MAX_SLAB_BYTES {
                    return Err(format!("invalid EVBD file size {file_len}"));
                }
                file_len
            }
        };

        let ptr = unsafe { mmap(std::ptr::null_mut(), len, PROT_READ, MAP_PRIVATE, fd, 0) };
        let map_failed = usize::MAX as *mut c_void;
        if ptr != map_failed && !ptr.is_null() {
            return Ok(SlabBuf::Mapped(MmapSlab { ptr, len }));
        }

        // Fallback to `pread` if filesystem does not support `MAP_PRIVATE`.
        let mut buf = vec![0u8; len];
        let mut off = 0usize;
        while off < len {
            let n = unsafe { pread(fd, buf[off..].as_mut_ptr().cast(), len - off, off as i64) };
            if n < 0 {
                let err = std::io::Error::last_os_error();
                if err.kind() == std::io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(format!("pread from fd {fd} failed: {err}"));
            }
            if n == 0 {
                return Err(format!("unexpected EOF reading fd {fd} at offset {off}/{len}"));
            }
            off += n as usize;
        }
        Ok(SlabBuf::Owned(buf))
    }

    #[inline]
    const fn cmsg_align(len: usize) -> usize {
        let align = std::mem::size_of::<usize>();
        (len + align - 1) & !(align - 1)
    }

    /// Optional 16-byte extension header following `EvbdReqHdr` when `REQ_FLAG_HAS_CUT_OPTS` is set.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct EvbdCutOptsExt {
        pub coalesce_lane_group: u32,
        pub coalesce_max_steps: u32,
        pub hard_max_cut_steps: u32,
        pub max_cut_plan_bytes: u32,
    }

    impl EvbdCutOptsExt {
        pub fn from_le_bytes(b: [u8; 16]) -> Self {
            Self {
                coalesce_lane_group: u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
                coalesce_max_steps: u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
                hard_max_cut_steps: u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
                max_cut_plan_bytes: u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
            }
        }

        pub fn to_cut_plan_options(self) -> CutPlanOptions {
            CutPlanOptions {
                coalesce_lane_group: (self.coalesce_lane_group as usize).max(1),
                coalesce_max_steps: self.coalesce_max_steps as usize,
                hard_max_cut_steps: self.hard_max_cut_steps as usize,
                max_cut_plan_bytes: self.max_cut_plan_bytes as usize,
            }
        }
    }

    /// Receive one 16-byte `EvbdReqHdr` + optional `SCM_RIGHTS` memfd (and optional 16-byte
    /// `EvbdCutOptsExt` when `REQ_FLAG_HAS_CUT_OPTS` is set) over `AF_UNIX` socket `sock_fd`.
    /// Returns `Ok(None)` on clean EOF.
    pub fn recv_evbd_sock_req(
        sock_fd: RawFd,
    ) -> Result<Option<(EvbdReqHdr, CutPlanOptions, Option<RawFd>)>, String> {
        let mut hdr_buf = [0u8; 16];
        let mut got = 0usize;
        let mut received_fd: Option<RawFd> = None;

        // Properly aligned control message buffer for SCM_RIGHTS (up to 4 fds just in case).
        #[repr(C, align(8))]
        struct CtrlBuf([u8; 64]);

        while got < 16 {
            let mut iov = IoVec {
                iov_base: hdr_buf[got..].as_mut_ptr().cast(),
                iov_len: 16 - got,
            };
            let mut ctrl = CtrlBuf([0u8; 64]);
            let mut msg = MsgHdr {
                msg_name: std::ptr::null_mut(),
                msg_namelen: 0,
                msg_iov: &mut iov,
                msg_iovlen: 1,
                msg_control: ctrl.0.as_mut_ptr().cast(),
                msg_controllen: ctrl.0.len(),
                msg_flags: 0,
            };
            let n = unsafe { recvmsg(sock_fd, &mut msg, MSG_CMSG_CLOEXEC) };
            if n < 0 {
                let err = std::io::Error::last_os_error();
                if err.kind() == std::io::ErrorKind::Interrupted {
                    continue;
                }
                if let Some(fd) = received_fd.take() {
                    unsafe {
                        close(fd);
                    }
                }
                return Err(format!("recvmsg on sock-fd {sock_fd} failed: {err}"));
            }
            if n == 0 {
                if let Some(fd) = received_fd.take() {
                    unsafe {
                        close(fd);
                    }
                }
                if got == 0 {
                    return Ok(None);
                }
                return Err(format!("truncated EVBD socket header ({got}/16 bytes)"));
            }
            got += n as usize;

            // Walk any ancillary control messages and extract SCM_RIGHTS fd (closing extras).
            let mut off = 0usize;
            let hdr_sz = cmsg_align(std::mem::size_of::<CMsgHdr>());
            while off + std::mem::size_of::<CMsgHdr>() <= msg.msg_controllen {
                let cm = unsafe { &*(ctrl.0.as_ptr().add(off) as *const CMsgHdr) };
                if cm.cmsg_len < std::mem::size_of::<CMsgHdr>()
                    || off + cm.cmsg_len > msg.msg_controllen
                {
                    break;
                }
                if cm.cmsg_level == SOL_SOCKET && cm.cmsg_type == SCM_RIGHTS {
                    let data_start = off + hdr_sz;
                    let data_end = off + cm.cmsg_len;
                    let mut p = data_start;
                    while p + std::mem::size_of::<c_int>() <= data_end {
                        let fd = unsafe {
                            std::ptr::read_unaligned(ctrl.0.as_ptr().add(p) as *const c_int)
                        };
                        if received_fd.is_none() {
                            received_fd = Some(fd);
                        } else if fd >= 0 {
                            unsafe {
                                close(fd);
                            }
                        }
                        p += std::mem::size_of::<c_int>();
                    }
                }
                let step = cmsg_align(cm.cmsg_len);
                if step == 0 {
                    break;
                }
                off += step;
            }
        }

        let hdr = EvbdReqHdr::from_le_bytes(hdr_buf);
        let mut cut_opts = CutPlanOptions::default();
        if (hdr.req_flags & REQ_FLAG_HAS_CUT_OPTS) != 0 {
            let mut ext_buf = [0u8; 16];
            let mut ext_got = 0usize;
            while ext_got < 16 {
                let mut iov = IoVec {
                    iov_base: ext_buf[ext_got..].as_mut_ptr().cast(),
                    iov_len: 16 - ext_got,
                };
                let mut ctrl = CtrlBuf([0u8; 64]);
                let mut msg = MsgHdr {
                    msg_name: std::ptr::null_mut(),
                    msg_namelen: 0,
                    msg_iov: &mut iov,
                    msg_iovlen: 1,
                    msg_control: ctrl.0.as_mut_ptr().cast(),
                    msg_controllen: ctrl.0.len(),
                    msg_flags: 0,
                };
                let n = unsafe { recvmsg(sock_fd, &mut msg, MSG_CMSG_CLOEXEC) };
                if n < 0 {
                    let err = std::io::Error::last_os_error();
                    if err.kind() == std::io::ErrorKind::Interrupted {
                        continue;
                    }
                    if let Some(fd) = received_fd.take() {
                        unsafe {
                            close(fd);
                        }
                    }
                    return Err(format!("recvmsg cut-opts ext on sock-fd {sock_fd} failed: {err}"));
                }
                if n == 0 {
                    if let Some(fd) = received_fd.take() {
                        unsafe {
                            close(fd);
                        }
                    }
                    return Err(format!(
                        "truncated EVBD cut-opts extension header ({ext_got}/16 bytes)"
                    ));
                }
                ext_got += n as usize;
                // Extract fd if it arrived on the extension read, closing any extras.
                let mut off = 0usize;
                let hdr_sz = cmsg_align(std::mem::size_of::<CMsgHdr>());
                while off + std::mem::size_of::<CMsgHdr>() <= msg.msg_controllen {
                    let cm = unsafe { &*(ctrl.0.as_ptr().add(off) as *const CMsgHdr) };
                    if cm.cmsg_len < std::mem::size_of::<CMsgHdr>()
                        || off + cm.cmsg_len > msg.msg_controllen
                    {
                        break;
                    }
                    if cm.cmsg_level == SOL_SOCKET && cm.cmsg_type == SCM_RIGHTS {
                        let data_start = off + hdr_sz;
                        let data_end = off + cm.cmsg_len;
                        let mut p = data_start;
                        while p + std::mem::size_of::<c_int>() <= data_end {
                            let fd = unsafe {
                                std::ptr::read_unaligned(ctrl.0.as_ptr().add(p) as *const c_int)
                            };
                            if received_fd.is_none() {
                                received_fd = Some(fd);
                            } else if fd >= 0 {
                                unsafe {
                                    close(fd);
                                }
                            }
                            p += std::mem::size_of::<c_int>();
                        }
                    }
                    let step = cmsg_align(cm.cmsg_len);
                    if step == 0 {
                        break;
                    }
                    off += step;
                }
            }
            cut_opts = EvbdCutOptsExt::from_le_bytes(ext_buf).to_cut_plan_options();
        }

        Ok(Some((hdr, cut_opts, received_fd)))
    }

    /// Pack all reply blobs contiguously into a `memfd_create` fd and send a 16-byte header
    /// (`magic = b"ECRT"`, `req_id: u32`, `total_bytes: u64`) + `SCM_RIGHTS` fd over `sock_fd`.
    pub fn send_blobs_over_memfd_sock(
        sock_fd: RawFd,
        req_id: u32,
        blobs: &[crate::json_cli::BinaryBlob],
    ) -> Result<(), String> {
        let total_bytes: usize = blobs.iter().map(|b| b.bytes.len()).sum();
        if total_bytes == 0 {
            return Ok(());
        }
        let name = c"pare_cert_reply";
        let mfd = unsafe { memfd_create(name.as_ptr(), MFD_CLOEXEC) };
        if mfd < 0 {
            return Err(format!(
                "memfd_create for cert reply failed: {}",
                std::io::Error::last_os_error()
            ));
        }

        for blob in blobs {
            let mut off = 0usize;
            while off < blob.bytes.len() {
                let n = unsafe {
                    write(
                        mfd,
                        blob.bytes[off..].as_ptr().cast(),
                        blob.bytes.len() - off,
                    )
                };
                if n < 0 {
                    let err = std::io::Error::last_os_error();
                    if err.kind() == std::io::ErrorKind::Interrupted {
                        continue;
                    }
                    unsafe {
                        close(mfd);
                    }
                    return Err(format!("write to cert reply memfd failed: {err}"));
                }
                if n == 0 {
                    unsafe {
                        close(mfd);
                    }
                    return Err("zero-byte write to cert reply memfd".to_string());
                }
                off += n as usize;
            }
        }
        unsafe {
            lseek(mfd, 0, SEEK_SET);
        }

        let mut hdr_buf = [0u8; 16];
        hdr_buf[0..4].copy_from_slice(b"ECRT");
        hdr_buf[4..8].copy_from_slice(&req_id.to_le_bytes());
        hdr_buf[8..16].copy_from_slice(&(total_bytes as u64).to_le_bytes());

        #[repr(C, align(8))]
        struct CtrlBuf([u8; 64]);
        let mut ctrl = CtrlBuf([0u8; 64]);
        let hdr_sz = cmsg_align(std::mem::size_of::<CMsgHdr>());
        let cmsg_len = hdr_sz + std::mem::size_of::<c_int>();
        let space = cmsg_align(cmsg_len);
        unsafe {
            let cm = &mut *(ctrl.0.as_mut_ptr() as *mut CMsgHdr);
            cm.cmsg_len = cmsg_len;
            cm.cmsg_level = SOL_SOCKET;
            cm.cmsg_type = SCM_RIGHTS;
            std::ptr::write_unaligned(ctrl.0.as_mut_ptr().add(hdr_sz) as *mut c_int, mfd);
        }

        let mut sent = 0usize;
        while sent < 16 {
            let mut iov = IoVec {
                iov_base: hdr_buf[sent..].as_mut_ptr().cast(),
                iov_len: 16 - sent,
            };
            let msg = MsgHdr {
                msg_name: std::ptr::null_mut(),
                msg_namelen: 0,
                msg_iov: &mut iov,
                msg_iovlen: 1,
                msg_control: if sent == 0 {
                    ctrl.0.as_mut_ptr().cast()
                } else {
                    std::ptr::null_mut()
                },
                msg_controllen: if sent == 0 { space } else { 0 },
                msg_flags: 0,
            };
            let n = unsafe { sendmsg(sock_fd, &msg, MSG_NOSIGNAL) };
            if n < 0 {
                let err = std::io::Error::last_os_error();
                if err.kind() == std::io::ErrorKind::Interrupted {
                    continue;
                }
                unsafe {
                    close(mfd);
                }
                return Err(format!("sendmsg cert reply on sock-fd {sock_fd} failed: {err}"));
            }
            if n == 0 {
                unsafe {
                    close(mfd);
                }
                return Err("sendmsg cert reply wrote 0 bytes".to_string());
            }
            sent += n as usize;
        }

        unsafe {
            close(mfd);
        }
        Ok(())
    }
}

#[cfg(target_os = "linux")]
use linux_ipc::munmap;

/// Load an EVBD slab from a filesystem path (including `/proc/<pid>/fd/<n>` or regular file),
/// using zero-copy `mmap` on Linux when possible and falling back to `std::fs::read`.
pub fn load_slab_from_path(path: &str) -> Result<SlabBuf, String> {
    #[cfg(target_os = "linux")]
    {
        use std::os::fd::AsRawFd;
        let file = std::fs::File::open(path)
            .map_err(|e| format!("failed opening EVBD path '{path}': {e}"))?;
        if let Ok(mapped) = linux_ipc::mmap_or_read_fd(file.as_raw_fd(), None) {
            return Ok(mapped);
        }
        // Fallback for non-seekable streams/FIFOs.
        let mut f = file;
        let mut buf = Vec::new();
        f.read_to_end(&mut buf)
            .map_err(|e| format!("failed reading EVBD path '{path}': {e}"))?;
        if buf.len() > MAX_SLAB_BYTES {
            return Err(format!("EVBD slab exceeds MAX_SLAB_BYTES ({})", buf.len()));
        }
        Ok(SlabBuf::Owned(buf))
    }
    #[cfg(not(target_os = "linux"))]
    {
        let buf = std::fs::read(path)
            .map_err(|e| format!("failed reading EVBD path '{path}': {e}"))?;
        if buf.len() > MAX_SLAB_BYTES {
            return Err(format!("EVBD slab exceeds MAX_SLAB_BYTES ({})", buf.len()));
        }
        Ok(SlabBuf::Owned(buf))
    }
}

/// Load an EVBD slab from an already-open file descriptor (without closing it).
pub fn load_slab_from_fd(fd: i32, exact_len: Option<usize>) -> Result<SlabBuf, String> {
    #[cfg(target_os = "linux")]
    {
        linux_ipc::mmap_or_read_fd(fd, exact_len)
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (fd, exact_len);
        Err("raw fd EVBD loading is only supported on Linux".to_string())
    }
}

// ---------------------------------------------------------------------------
// `--serve-bin` Server Loop (Mode A Pipe Framing + Mode B `SCM_RIGHTS` + NDJSON)
// ---------------------------------------------------------------------------

fn error_json_line(msg: &str, req_id: Option<u64>) -> String {
    let mut m = std::collections::BTreeMap::new();
    m.insert("ok".to_string(), crate::json_cli::Json::Bool(false));
    m.insert("error".to_string(), crate::json_cli::Json::Str(msg.to_string()));
    if let Some(id) = req_id {
        m.insert("req_id".to_string(), crate::json_cli::Json::Int(id as i128));
    }
    crate::json_cli::Json::Object(m).to_json_string()
}

fn error_reply(msg: &str, req_id: Option<u64>) -> crate::json_cli::FramedReply {
    crate::json_cli::FramedReply {
        json: error_json_line(msg, req_id),
        framing: crate::json_cli::CertFraming::Base64,
        blobs: Vec::new(),
        req_id,
    }
}

fn write_framed_reply<W: Write>(
    out: &mut W,
    reply: crate::json_cli::FramedReply,
    sock_fd: Option<i32>,
) -> Result<(), String> {
    match reply.framing {
        crate::json_cli::CertFraming::Base64 => {
            writeln!(out, "{}", reply.json).map_err(|e| format!("failed writing stdout: {e}"))?;
        }
        crate::json_cli::CertFraming::Binary => {
            let mut hdr = format!("R {} {}", reply.json.len(), reply.blobs.len());
            for b in &reply.blobs {
                hdr.push(' ');
                hdr.push_str(&b.bytes.len().to_string());
            }
            hdr.push('\n');
            out.write_all(hdr.as_bytes())
                .map_err(|e| format!("failed writing binary reply header: {e}"))?;
            out.write_all(reply.json.as_bytes())
                .map_err(|e| format!("failed writing binary reply json: {e}"))?;
            for b in &reply.blobs {
                out.write_all(&b.bytes)
                    .map_err(|e| format!("failed writing binary reply blob: {e}"))?;
            }
        }
        crate::json_cli::CertFraming::Memfd => {
            #[cfg(target_os = "linux")]
            {
                let Some(sfd) = sock_fd else {
                    let err = error_json_line(
                        "cert_framing='memfd' requires --sock-fd on Linux",
                        reply.req_id,
                    );
                    writeln!(out, "{err}").map_err(|e| format!("failed writing stdout: {e}"))?;
                    out.flush().map_err(|e| format!("failed flushing stdout: {e}"))?;
                    return Ok(());
                };
                if !reply.blobs.is_empty() {
                    let rid = reply.req_id.unwrap_or(0) as u32;
                    linux_ipc::send_blobs_over_memfd_sock(sfd, rid, &reply.blobs)?;
                }
                writeln!(out, "{}", reply.json)
                    .map_err(|e| format!("failed writing stdout: {e}"))?;
            }
            #[cfg(not(target_os = "linux"))]
            {
                let _ = sock_fd;
                let err = error_json_line(
                    "cert_framing='memfd' is only supported on Linux",
                    reply.req_id,
                );
                writeln!(out, "{err}").map_err(|e| format!("failed writing stdout: {e}"))?;
            }
        }
    }
    out.flush()
        .map_err(|e| format!("failed flushing stdout: {e}"))?;
    Ok(())
}

fn solve_slab_to_reply(
    prefix: &mut Option<crate::bv_cert::BlastPrefix>,
    slab: &[u8],
    timeout_ms: u64,
    req_flags: u32,
    cut_opts: CutPlanOptions,
    req_id: Option<u64>,
    cert_max_bytes: usize,
    allow_memfd: bool,
) -> crate::json_cli::FramedReply {
    let produce_model = (req_flags & REQ_FLAG_PRODUCE_MODEL) != 0;
    let enable_fraig = (req_flags & REQ_FLAG_FRAIG) != 0;
    let emit_cuts = (req_flags & REQ_FLAG_EMIT_CUTS) != 0;
    let emit_cert = (req_flags & REQ_FLAG_EMIT_CERT) != 0;
    let want_bin = (req_flags & REQ_FLAG_BIN_CERT_REPLY) != 0;
    let want_memfd = (req_flags & REQ_FLAG_MEMFD_CERT_REPLY) != 0;
    if want_memfd && !allow_memfd {
        return error_reply(
            "REQ_FLAG_MEMFD_CERT_REPLY requires --sock-fd on Linux",
            req_id,
        );
    }
    let framing = if want_memfd {
        crate::json_cli::CertFraming::Memfd
    } else if want_bin {
        crate::json_cli::CertFraming::Binary
    } else {
        crate::json_cli::CertFraming::Base64
    };
    let max_threads = crate::json_cli::default_threads();

    if emit_cert {
        return match crate::bv_cert::solve_evbd_certified_cached(
            slab,
            timeout_ms,
            produce_model,
            enable_fraig,
            emit_cuts,
            max_threads,
            cut_opts,
            cert_max_bytes,
            Some(prefix),
        ) {
            Ok(res) => {
                let (j, blobs) = crate::json_cli::format_certified_solve_result_with_blobs(
                    res,
                    produce_model,
                    emit_cuts,
                    req_id,
                    framing,
                );
                crate::json_cli::FramedReply {
                    json: j.to_json_string(),
                    framing,
                    blobs,
                    req_id,
                }
            }
            Err(msg) => error_reply(&msg, req_id),
        };
    }

    match solve_evbd_with_options(
        slab,
        timeout_ms,
        produce_model,
        enable_fraig,
        emit_cuts,
        max_threads,
        cut_opts,
    ) {
        Ok(res) => {
            let mut j =
                crate::json_cli::format_solve_result_json(res, produce_model, emit_cuts, req_id);
            if framing != crate::json_cli::CertFraming::Base64 {
                if let crate::json_cli::Json::Object(ref mut m) = j {
                    crate::json_cli::attach_binary_blobs_metadata(m, framing, &[]);
                }
            }
            crate::json_cli::FramedReply {
                json: j.to_json_string(),
                framing,
                blobs: Vec::new(),
                req_id,
            }
        }
        Err(msg) => error_reply(&msg, req_id),
    }
}

fn parse_flags_hex(tok: &str) -> Result<u32, String> {
    let s = tok
        .strip_prefix("0x")
        .or_else(|| tok.strip_prefix("0X"))
        .unwrap_or(tok);
    u32::from_str_radix(s, 16).map_err(|_| format!("invalid flags_hex '{tok}'"))
}

fn parse_optional_tail(
    parts: &[&str],
    flags: u32,
) -> Result<(CutPlanOptions, Option<u64>, usize), String> {
    let mut cut_opts = CutPlanOptions::default();
    let mut req_id = None;
    let mut cert_max_bytes = crate::lrat::DEFAULT_CERT_MAX_BYTES;
    let cert_only_pos3 =
        (flags & REQ_FLAG_EMIT_CERT) != 0 && (flags & REQ_FLAG_EMIT_CUTS) == 0;
    let mut pos_idx = 0usize;
    for &tok in parts {
        if let Some((k, v)) = tok.split_once('=') {
            match k {
                "coalesce_lane_group" => {
                    cut_opts.coalesce_lane_group = v
                        .parse::<usize>()
                        .map_err(|_| format!("invalid coalesce_lane_group '{v}'"))?;
                }
                "coalesce_max_steps" => {
                    cut_opts.coalesce_max_steps = v
                        .parse::<usize>()
                        .map_err(|_| format!("invalid coalesce_max_steps '{v}'"))?;
                }
                "hard_max_cut_steps" => {
                    cut_opts.hard_max_cut_steps = v
                        .parse::<usize>()
                        .map_err(|_| format!("invalid hard_max_cut_steps '{v}'"))?;
                }
                "max_cut_plan_bytes" => {
                    cut_opts.max_cut_plan_bytes = v
                        .parse::<usize>()
                        .map_err(|_| format!("invalid max_cut_plan_bytes '{v}'"))?;
                }
                "req_id" => {
                    req_id = Some(
                        v.parse::<u64>()
                            .map_err(|_| format!("invalid req_id '{v}'"))?,
                    );
                }
                "cert_max_bytes" | "max_cert_bytes" => {
                    let parsed = v
                        .parse::<usize>()
                        .map_err(|_| format!("invalid cert_max_bytes '{v}'"))?;
                    if parsed > 0 {
                        cert_max_bytes = parsed;
                    }
                }
                _ => return Err(format!("unknown --serve-bin header option '{k}'")),
            }
        } else {
            match pos_idx {
                0 => {
                    cut_opts.coalesce_lane_group = tok
                        .parse::<usize>()
                        .map_err(|_| format!("invalid coalesce_lane_group '{tok}'"))?;
                }
                1 => {
                    cut_opts.coalesce_max_steps = tok
                        .parse::<usize>()
                        .map_err(|_| format!("invalid coalesce_max_steps '{tok}'"))?;
                }
                2 => {
                    req_id = Some(
                        tok.parse::<u64>()
                            .map_err(|_| format!("invalid req_id '{tok}'"))?,
                    );
                }
                3 if cert_only_pos3 => {
                    let parsed = tok
                        .parse::<usize>()
                        .map_err(|_| format!("invalid cert_max_bytes '{tok}'"))?;
                    if parsed > 0 {
                        cert_max_bytes = parsed;
                    }
                }
                3 => {
                    cut_opts.hard_max_cut_steps = tok
                        .parse::<usize>()
                        .map_err(|_| format!("invalid hard_max_cut_steps '{tok}'"))?;
                }
                4 => {
                    cut_opts.max_cut_plan_bytes = tok
                        .parse::<usize>()
                        .map_err(|_| format!("invalid max_cut_plan_bytes '{tok}'"))?;
                }
                5 => {
                    let parsed = tok
                        .parse::<usize>()
                        .map_err(|_| format!("invalid cert_max_bytes '{tok}'"))?;
                    if parsed > 0 {
                        cert_max_bytes = parsed;
                    }
                }
                _ => return Err(format!("unexpected trailing --serve-bin header token '{tok}'")),
            }
            pos_idx += 1;
        }
    }
    Ok((cut_opts, req_id, cert_max_bytes))
}

/// Read and process one request from `reader` (Mode A `B ...`, path `M ...`, or NDJSON `{...}`).
/// Returns `Ok(false)` on clean EOF.
fn handle_one_stdin_request<R: BufRead, W: Write>(
    prefix: &mut Option<crate::bv_cert::BlastPrefix>,
    reader: &mut R,
    out: &mut W,
    bitwuzla: Option<&BitwuzlaWorker>,
    line_buf: &mut Vec<u8>,
    sock_fd: Option<i32>,
) -> Result<bool, String> {
    let allow_memfd = cfg!(target_os = "linux") && sock_fd.is_some();
    loop {
        line_buf.clear();
        let n = reader
            .read_until(b'\n', line_buf)
            .map_err(|e| format!("failed reading stdin header: {e}"))?;
        if n == 0 {
            return Ok(false);
        }
        let header = std::str::from_utf8(line_buf)
            .map_err(|_| "non-UTF8 header line on stdin".to_string())?
            .trim();
        if header.is_empty() {
            continue;
        }

        let resp = if header.starts_with('{') {
            crate::json_cli::handle_request_with_blobs(header, bitwuzla, true, allow_memfd)
        } else if let Some(rest) = header.strip_prefix("B ") {
            let parts: Vec<&str> = rest.split_whitespace().collect();
            if parts.len() < 3 {
                let err_line = error_json_line(
                    "invalid B header: expected 'B <slab_bytes> <timeout_ms> <flags_hex>'",
                    None,
                );
                writeln!(out, "{err_line}").map_err(|e| format!("failed writing stdout: {e}"))?;
                out.flush().map_err(|e| format!("failed flushing stdout: {e}"))?;
                return Err("malformed B header lost stream framing".to_string());
            }
            let slab_bytes: usize = match parts[0].parse() {
                Ok(v) if v <= MAX_SLAB_BYTES => v,
                _ => {
                    let err_line =
                        error_json_line(&format!("invalid slab_bytes '{}'", parts[0]), None);
                    writeln!(out, "{err_line}")
                        .map_err(|e| format!("failed writing stdout: {e}"))?;
                    out.flush().map_err(|e| format!("failed flushing stdout: {e}"))?;
                    return Err("invalid slab_bytes lost stream framing".to_string());
                }
            };
            // Always consume exact `slab_bytes` so subsequent requests stay in sync!
            let mut slab = vec![0u8; slab_bytes];
            reader
                .read_exact(&mut slab)
                .map_err(|e| format!("failed reading {slab_bytes}-byte EVBD slab from stdin: {e}"))?;

            let parsed_timeout = parts[1]
                .parse::<u64>()
                .map_err(|_| format!("invalid timeout_ms '{}'", parts[1]));
            let parsed_flags = parse_flags_hex(parts[2]);
            match (parsed_timeout, parsed_flags) {
                (Ok(timeout_ms), Ok(flags)) => match parse_optional_tail(&parts[3..], flags) {
                    Ok((cut_opts, req_id, cert_max_bytes)) => solve_slab_to_reply(
                        prefix,
                        &slab,
                        timeout_ms,
                        flags,
                        cut_opts,
                        req_id,
                        cert_max_bytes,
                        allow_memfd,
                    ),
                    Err(e) => error_reply(&e, None),
                },
                (Err(e), _) | (_, Err(e)) => error_reply(&e, None),
            }
        } else if let Some(rest) = header.strip_prefix("M ") {
            let parts: Vec<&str> = rest.split_whitespace().collect();
            if parts.len() < 3 {
                error_reply(
                    "invalid M header: expected 'M <path> <timeout_ms> <flags_hex>'",
                    None,
                )
            } else {
                let path = parts[0];
                let parsed_timeout = parts[1]
                    .parse::<u64>()
                    .map_err(|_| format!("invalid timeout_ms '{}'", parts[1]));
                let parsed_flags = parse_flags_hex(parts[2]);
                match (parsed_timeout, parsed_flags) {
                    (Ok(timeout_ms), Ok(flags)) => match parse_optional_tail(&parts[3..], flags) {
                        Ok((cut_opts, req_id, cert_max_bytes)) => match load_slab_from_path(path) {
                            Ok(slab) => solve_slab_to_reply(
                                prefix,
                                slab.as_slice(),
                                timeout_ms,
                                flags,
                                cut_opts,
                                req_id,
                                cert_max_bytes,
                                allow_memfd,
                            ),
                            Err(e) => error_reply(&e, req_id),
                        },
                        Err(e) => error_reply(&e, None),
                    },
                    (Err(e), _) | (_, Err(e)) => error_reply(&e, None),
                }
            }
        } else {
            error_reply(
                "unrecognized --serve-bin request header (expected 'B ...', 'M ...', or JSON)",
                None,
            )
        };

        write_framed_reply(out, resp, sock_fd)?;
        return Ok(true);
    }
}

/// Run persistent `--serve-bin` binary-DAG server.
///
/// - When `sock_fd` is `None`: serves Mode A (`B <len> <timeout_ms> <flags_hex>\n<slab>`),
///   path framing (`M <path> <timeout_ms> <flags_hex>\n`), and backward-compatible NDJSON
///   requests on `stdin`/`stdout`, with opt-in binary cert replies (`R <json_len> <n_blobs> ...`).
/// - When `sock_fd` is `Some(fd)` (Linux): multiplexes Mode B zero-copy `SCM_RIGHTS` `memfd`
///   requests on `fd` alongside Mode A / NDJSON on `stdin`, supporting both `R ...` binary
///   replies on stdout and zero-copy `SCM_RIGHTS` `memfd` cert replies back over `fd`.
pub fn run_serve_bin(
    sock_fd: Option<i32>,
    bitwuzla: Option<&BitwuzlaWorker>,
) -> Result<(), String> {
    let stdin = std::io::stdin();
    let mut reader = BufReader::with_capacity(64 * 1024, stdin.lock());
    let mut stdout = std::io::stdout().lock();
    let mut line_buf = Vec::with_capacity(256);
    let mut prefix = None;

    let Some(sfd) = sock_fd else {
        while handle_one_stdin_request(&mut prefix, &mut reader, &mut stdout, bitwuzla, &mut line_buf, None)? {}
        return Ok(());
    };

    #[cfg(not(target_os = "linux"))]
    {
        let _ = (sfd, &mut reader, &mut stdout, &mut line_buf);
        Err("--sock-fd SCM_RIGHTS memfd transport is only supported on Linux".to_string())
    }

    #[cfg(target_os = "linux")]
    {
        use linux_ipc::{POLLERR, POLLHUP, POLLIN, POLLNVAL, PollFd, close, poll, recv_evbd_sock_req};
        use std::os::fd::AsRawFd;

        if sfd < 0 {
            return Err(format!("invalid --sock-fd {sfd}"));
        }
        let stdin_fd = reader.get_ref().as_raw_fd();
        let mut stdin_open = true;
        let mut sock_open = true;

        while sock_open {
            // Drain any already-buffered stdin data before blocking in `poll`.
            if stdin_open && !reader.buffer().is_empty() {
                if !handle_one_stdin_request(
                    &mut prefix,
                    &mut reader,
                    &mut stdout,
                    bitwuzla,
                    &mut line_buf,
                    Some(sfd),
                )? {
                    stdin_open = false;
                }
                continue;
            }

            let mut pfds = [
                PollFd {
                    fd: sfd,
                    events: POLLIN,
                    revents: 0,
                },
                PollFd {
                    fd: stdin_fd,
                    events: POLLIN,
                    revents: 0,
                },
            ];
            let nfds = if stdin_open { 2 } else { 1 };
            let rc = unsafe { poll(pfds.as_mut_ptr(), nfds, -1) };
            if rc < 0 {
                let err = std::io::Error::last_os_error();
                if err.kind() == std::io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(format!("poll failed in --serve-bin: {err}"));
            }

            if (pfds[0].revents & (POLLIN | POLLHUP | POLLERR | POLLNVAL)) != 0 {
                match recv_evbd_sock_req(sfd)? {
                    None => {
                        sock_open = false;
                    }
                    Some((hdr, cut_opts, fd_opt)) => {
                        let req_id = Some(hdr.req_id as u64);
                        let resp = match fd_opt {
                            None => error_reply(
                                "missing SCM_RIGHTS memfd in EVBD socket request",
                                req_id,
                            ),
                            Some(memfd) => {
                                let r = match linux_ipc::mmap_or_read_fd(
                                    memfd,
                                    Some(hdr.slab_bytes as usize),
                                ) {
                                    Ok(slab) => solve_slab_to_reply(
                                        &mut prefix,
                                        slab.as_slice(),
                                        hdr.timeout_ms as u64,
                                        hdr.req_flags,
                                        cut_opts,
                                        req_id,
                                        crate::lrat::DEFAULT_CERT_MAX_BYTES,
                                        true,
                                    ),
                                    Err(e) => error_reply(&e, req_id),
                                };
                                // `slab` has already been dropped (`munmap` called) before closing `memfd`.
                                unsafe {
                                    close(memfd);
                                }
                                r
                            }
                        };
                        write_framed_reply(&mut stdout, resp, Some(sfd))?;
                    }
                }
            }

            if stdin_open && (pfds[1].revents & (POLLIN | POLLHUP | POLLERR | POLLNVAL)) != 0 {
                if !handle_one_stdin_request(
                    &mut prefix,
                    &mut reader,
                    &mut stdout,
                    bitwuzla,
                    &mut line_buf,
                    Some(sfd),
                )? {
                    stdin_open = false;
                }
            }
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Minimal EVBD v1 Builder (for unit/integration tests and programmatic callers)
// ---------------------------------------------------------------------------

/// Programmatic `EVBD` v1 binary-DAG slab builder (zero dependencies).
#[derive(Debug, Clone, Default)]
pub struct EvbdBuilder {
    nodes: Vec<u8>,
    args_arena: Vec<u32>,
    sym_table: Vec<(u32, u32)>,
    sym_map: HashMap<String, u32>,
    str_arena: Vec<u8>,
    const_arena: Vec<u8>,
    flags: u16,
    num_nodes: u32,
}

impl EvbdBuilder {
    pub fn new() -> Self {
        Self {
            flags: FLAG_HAS_CRC32,
            ..Self::default()
        }
    }

    pub fn intern_sym(&mut self, name: &str) -> u32 {
        if let Some(&id) = self.sym_map.get(name) {
            return id;
        }
        let id = self.sym_table.len() as u32;
        let off = self.str_arena.len() as u32;
        let len = name.len() as u32;
        self.str_arena.extend_from_slice(name.as_bytes());
        self.sym_table.push((off, len));
        self.sym_map.insert(name.to_string(), id);
        id
    }

    fn push_raw(&mut self, op: u8, sort_kind: u8, arity_bits: u8, width: u16, a0: u32, a1: u32) -> u32 {
        let id = self.num_nodes;
        self.num_nodes += 1;
        self.nodes.push(op);
        self.nodes.push((sort_kind << 6) | (arity_bits & 0x3F));
        self.nodes.extend_from_slice(&width.to_le_bytes());
        self.nodes.extend_from_slice(&a0.to_le_bytes());
        self.nodes.extend_from_slice(&a1.to_le_bytes());
        id
    }

    pub fn bool_const(&mut self, v: bool) -> u32 {
        self.push_raw(if v { OP_TRUE } else { OP_FALSE }, SORT_BOOL, 0, 1, 0, 0)
    }

    pub fn sym_bool(&mut self, name: &str) -> u32 {
        let sid = self.intern_sym(name);
        self.push_raw(OP_SYM, SORT_BOOL, 0, 1, sid, 0)
    }

    pub fn sym_bv(&mut self, name: &str, width: u16) -> u32 {
        let sid = self.intern_sym(name);
        self.push_raw(OP_SYM, SORT_BV, 0, width, sid, 0)
    }

    pub fn sym_array(&mut self, name: &str, idx_w: u16, elem_w: u16) -> u32 {
        self.flags |= FLAG_HAS_ARRAYS;
        let sid = self.intern_sym(name);
        self.push_raw(OP_SYM, SORT_ARRAY, 0, idx_w, sid, elem_w as u32)
    }

    pub fn bv_u64(&mut self, val: u64, width: u16) -> u32 {
        self.push_raw(OP_BNUM, SORT_BV, 0, width, val as u32, (val >> 32) as u32)
    }

    pub fn bv_wide(&mut self, le_bytes: &[u8], width: u16) -> u32 {
        let off = self.const_arena.len() as u32;
        self.const_arena.extend_from_slice(le_bytes);
        self.push_raw(OP_BNUM_WIDE, SORT_BV, 0, width, off, le_bytes.len() as u32)
    }

    pub fn unary(&mut self, op: u8, sort_kind: u8, width: u16, child: u32, param: u32) -> u32 {
        self.push_raw(op, sort_kind, 1, width, child, param)
    }

    pub fn binary(&mut self, op: u8, sort_kind: u8, width: u16, a: u32, b: u32) -> u32 {
        self.push_raw(op, sort_kind, 2, width, a, b)
    }

    pub fn nary(&mut self, op: u8, sort_kind: u8, width: u16, elem_w: u32, args: &[u32]) -> u32 {
        if sort_kind == SORT_ARRAY {
            self.flags |= FLAG_HAS_ARRAYS;
        }
        let arity = args.len();
        if arity == 1 && op != OP_UF_APP {
            return self.push_raw(op, sort_kind, 1, width, args[0], 0);
        }
        if arity == 2 && op != OP_UF_APP {
            return self.push_raw(op, sort_kind, 2, width, args[0], args[1]);
        }
        let off = self.args_arena.len() as u32;
        let arity_bits = if arity >= ARITY_EXT as usize {
            self.args_arena.push(arity as u32);
            ARITY_EXT
        } else {
            arity as u8
        };
        self.args_arena.extend_from_slice(args);
        self.push_raw(op, sort_kind, arity_bits, width, off, elem_w)
    }

    pub fn uf_app(&mut self, name: &str, sort_kind: u8, width: u16, args: &[u32]) -> u32 {
        self.flags |= FLAG_HAS_UF;
        let sid = self.intern_sym(name);
        let arity = args.len();
        let off = self.args_arena.len() as u32;
        let arity_bits = if arity >= ARITY_EXT as usize {
            self.args_arena.push(arity as u32);
            ARITY_EXT
        } else {
            arity as u8
        };
        self.args_arena.extend_from_slice(args);
        self.push_raw(OP_UF_APP, sort_kind, arity_bits, width, off, sid)
    }

    pub fn finish(&self, roots: &[u32]) -> Vec<u8> {
        let const_bytes = self.const_arena.len();
        let const_padded = (const_bytes + 3) & !3;
        let str_bytes = self.str_arena.len();
        let str_padded = (str_bytes + 3) & !3;
        let total = HEADER_SIZE
            + self.nodes.len()
            + self.args_arena.len() * 4
            + roots.len() * 4
            + self.sym_table.len() * 8
            + const_padded
            + str_padded;
        let mut slab = Vec::with_capacity(total);
        slab.extend_from_slice(MAGIC);
        slab.extend_from_slice(&VERSION.to_le_bytes());
        slab.extend_from_slice(&self.flags.to_le_bytes());
        slab.extend_from_slice(&self.num_nodes.to_le_bytes());
        slab.extend_from_slice(&(self.args_arena.len() as u32).to_le_bytes());
        slab.extend_from_slice(&(self.sym_table.len() as u32).to_le_bytes());
        slab.extend_from_slice(&(roots.len() as u32).to_le_bytes());
        slab.extend_from_slice(&(const_bytes as u32).to_le_bytes());
        slab.extend_from_slice(&(str_bytes as u32).to_le_bytes());
        slab.extend_from_slice(&(total as u32).to_le_bytes());
        slab.extend_from_slice(&0u32.to_le_bytes());
        slab.extend_from_slice(&0u64.to_le_bytes());

        slab.extend_from_slice(&self.nodes);
        for &a in &self.args_arena {
            slab.extend_from_slice(&a.to_le_bytes());
        }
        for &r in roots {
            slab.extend_from_slice(&r.to_le_bytes());
        }
        for &(off, len) in &self.sym_table {
            slab.extend_from_slice(&off.to_le_bytes());
            slab.extend_from_slice(&len.to_le_bytes());
        }
        slab.extend_from_slice(&self.const_arena);
        slab.resize(slab.len() + (const_padded - const_bytes), 0);
        slab.extend_from_slice(&self.str_arena);
        slab.resize(slab.len() + (str_padded - str_bytes), 0);

        let cksum = crc32(&slab[HEADER_SIZE..]);
        slab[36..40].copy_from_slice(&cksum.to_le_bytes());
        slab
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::smt2_parser::ModelVal;

    #[test]
    fn crc32_matches_standard_check_vector() {
        assert_eq!(crc32(b"123456789"), 0xCBF4_3926);
        assert_eq!(crc32(b""), 0x0000_0000);
    }

    #[test]
    fn sliced_crc_and_base64_cover_every_tail() {
        let data: Vec<u8> = (0..=255).collect();
        let mut crc = !0u32;
        for n in 0..=data.len() {
            assert_eq!(crc32(&data[..n]), !crc);
            assert_eq!(decode_base64(&encode_base64(&data[..n])).unwrap(), &data[..n]);
            if let Some(&b) = data.get(n) {
                crc = CRC32_TABLE[((crc ^ u32::from(b)) & 255) as usize] ^ (crc >> 8);
            }
        }
        assert_eq!(encode_base64(b"EVBD"), "RVZCRA==");
        assert_eq!(encode_base64(b"EVBD1"), "RVZCRDE=");
        assert_eq!(encode_base64(b"EVBD12"), "RVZCRDEy");
    }

    #[test]
    fn base64_and_hex_roundtrip_and_rejection() {
        let data = b"EVBD\x01\x00\x04\x00hello world\xff\x00";
        let hex: String = data.iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(decode_hex(&hex).unwrap(), data);
        assert_eq!(decode_hex(&format!("0x{hex}")).unwrap(), data);
        assert!(decode_hex("abc").is_err());
        assert!(decode_hex("zz").is_err());

        assert_eq!(decode_base64("RVZCRDE=").unwrap(), b"EVBD1");
        assert_eq!(decode_base64("RVZCRDEy").unwrap(), b"EVBD12");
        assert_eq!(decode_base64("RVZCRD==").unwrap(), b"EVBD");
        assert!(decode_base64("!!!").is_err());
        assert!(decode_base64("ABC").is_err());
    }

    #[test]
    fn evbd_basic_sat_unsat_and_model_extraction() {
        // SAT: (x + 1 == 42) && p
        let mut b = EvbdBuilder::new();
        let x = b.sym_bv("x", 32);
        let c1 = b.bv_u64(1, 32);
        let c42 = b.bv_u64(42, 32);
        let sum = b.binary(OP_BADD, SORT_BV, 32, x, c1);
        let eq = b.binary(OP_EQ, SORT_BOOL, 1, sum, c42);
        let p = b.sym_bool("flag_p");
        let slab = b.finish(&[eq, p]);

        let res = solve_evbd(&slab, 5000, true, true).unwrap();
        assert_eq!(res.status, SolveStatus::Sat);
        match res.model.get("x") {
            Some(ModelVal::BvHex(h)) => assert_eq!(h, "0x00000029"),
            other => panic!("unexpected model for x: {other:?}"),
        }
        match res.model.get("flag_p") {
            Some(ModelVal::Bool(true)) => {}
            other => panic!("unexpected model for flag_p: {other:?}"),
        }

        // UNSAT: (x ^ y) != (y ^ x)
        let mut b2 = EvbdBuilder::new();
        let x = b2.sym_bv("x", 64);
        let y = b2.sym_bv("y", 64);
        let xy = b2.binary(OP_BXOR, SORT_BV, 64, x, y);
        let yx = b2.binary(OP_BXOR, SORT_BV, 64, y, x);
        let ne = b2.binary(OP_DISTINCT, SORT_BOOL, 1, xy, yx);
        let slab2 = b2.finish(&[ne]);
        assert_eq!(solve_evbd(&slab2, 5000, false, true).unwrap().status, SolveStatus::Unsat);
    }

    #[test]
    fn evbd_rejects_malformed_slabs_fail_closed() {
        let mut b = EvbdBuilder::new();
        let x = b.sym_bv("x", 32);
        let c = b.bv_u64(5, 32);
        let eq = b.binary(OP_EQ, SORT_BOOL, 1, x, c);
        let good = b.finish(&[eq]);

        // 1. Short slab
        assert!(solve_evbd(&good[..20], 1000, false, true).is_err());
        // 2. Bad magic
        let mut bad = good.clone();
        bad[0] = b'X';
        assert!(solve_evbd(&bad, 1000, false, true).is_err());
        // 3. Bad version
        let mut bad = good.clone();
        bad[4] = 2;
        assert!(solve_evbd(&bad, 1000, false, true).is_err());
        // 4. Bad CRC32
        let mut bad = good.clone();
        bad[48] ^= 0x01;
        assert!(solve_evbd(&bad, 1000, false, true).unwrap_err().contains("CRC32"));
        // 5. Non-zero reserved bytes
        let mut bad = good.clone();
        bad[40] = 1;
        assert!(solve_evbd(&bad, 1000, false, true).is_err());
        // 6. Non-topological child (with CRC32 flag cleared)
        let mut bad = good.clone();
        bad[6] = 0;
        bad[7] = 0;
        let last_node_off = HEADER_SIZE + 2 * NODE_SIZE;
        bad[last_node_off + 4..last_node_off + 8].copy_from_slice(&2u32.to_le_bytes());
        assert!(solve_evbd(&bad, 1000, false, true).unwrap_err().contains("topological"));
        // 7. Unknown opcode > 54
        let mut bad = good.clone();
        bad[6] = 0;
        bad[last_node_off] = 99;
        assert!(solve_evbd(&bad, 1000, false, true).is_err());
        // 8. Reserved sort_kind == 3
        let mut bad = good.clone();
        bad[6] = 0;
        bad[last_node_off + 1] |= 0xC0;
        assert!(solve_evbd(&bad, 1000, false, true).is_err());
        // 9. Non-Bool root
        let mut bad = good.clone();
        bad[6] = 0;
        let roots_off = HEADER_SIZE + 3 * NODE_SIZE;
        bad[roots_off..roots_off + 4].copy_from_slice(&0u32.to_le_bytes()); // node 0 is BV(32)
        assert!(solve_evbd(&bad, 1000, false, true).unwrap_err().contains("Bool"));
    }

    #[cfg(all(target_os = "linux", target_pointer_width = "64"))]
    #[test]
    fn linux_msghdr_cmsghdr_abi_matches_glibc() {
        assert_eq!(std::mem::size_of::<linux_ipc::MsgHdr>(), 56);
        assert_eq!(std::mem::offset_of!(linux_ipc::MsgHdr, msg_name), 0);
        assert_eq!(std::mem::offset_of!(linux_ipc::MsgHdr, msg_namelen), 8);
        assert_eq!(std::mem::offset_of!(linux_ipc::MsgHdr, msg_iov), 16);
        assert_eq!(std::mem::offset_of!(linux_ipc::MsgHdr, msg_iovlen), 24);
        assert_eq!(std::mem::offset_of!(linux_ipc::MsgHdr, msg_control), 32);
        assert_eq!(std::mem::offset_of!(linux_ipc::MsgHdr, msg_controllen), 40);
        assert_eq!(std::mem::offset_of!(linux_ipc::MsgHdr, msg_flags), 48);
        assert_eq!(std::mem::size_of::<linux_ipc::CMsgHdr>(), 16);
        assert_eq!(std::mem::offset_of!(linux_ipc::CMsgHdr, cmsg_len), 0);
        assert_eq!(std::mem::offset_of!(linux_ipc::CMsgHdr, cmsg_level), 8);
        assert_eq!(std::mem::offset_of!(linux_ipc::CMsgHdr, cmsg_type), 12);
    }
}
