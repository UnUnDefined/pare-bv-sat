//! Independent raw SMT-LIB v2 exporter and pure-Rust SHA-256 digest for Pare obligations.
//!
//! Deliberately translates directly from raw un-normalized `Expr` + `Guard` trees (never
//! via `ring.rs` or `aig.rs`), so an external solver like Bitwuzla independently audits
//! our ring normalizer, guard specialization, AXIG bit-blaster, and CDCL core all at once.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use crate::ir::{Expr, Guard, Op, width_mask};

/// Export a self-contained `(set-logic QF_BV)` equivalence refutation obligation:
/// asserts `guard(k) /\ (orig != cand)`.
pub fn export_equiv_smt2(orig: &Expr, cand: &Expr, guard: &Guard, width: u32) -> String {
    let mut vars = BTreeSet::new();
    orig.vars(&mut vars);
    cand.vars(&mut vars);
    if matches!(
        guard,
        Guard::Eq(_) | Guard::Ge(_) | Guard::Le(_) | Guard::Range(_, _) | Guard::Pow2
    ) {
        vars.insert("k".to_string());
    }
    if matches!(guard, Guard::Pow2) {
        vars.insert("k_shift".to_string());
    }

    let mut out = String::with_capacity(512);
    out.push_str("(set-logic QF_BV)\n");
    for v in &vars {
        let _ = writeln!(out, "(declare-const {v} (_ BitVec {width}))");
    }

    if let Some(g_smt) = guard_to_smt2(guard, width) {
        let _ = writeln!(out, "(assert {g_smt})");
    }

    let out_w = orig.infer_width(width);
    let o_smt = expr_to_smt2(orig, width, out_w);
    let c_smt = expr_to_smt2(cand, width, out_w);
    let _ = writeln!(out, "(assert (distinct {o_smt} {c_smt}))");
    out.push_str("(check-sat)\n");
    out
}

pub fn guard_to_smt2(guard: &Guard, width: u32) -> Option<String> {
    let mask = width_mask(width);
    match *guard {
        Guard::Always => None,
        Guard::Eq(v) => Some(format!("(= k (_ bv{} {width}))", v & mask)),
        Guard::Ge(v) => Some(format!("(bvuge k (_ bv{} {width}))", v & mask)),
        Guard::Le(v) => Some(format!("(bvule k (_ bv{} {width}))", v & mask)),
        Guard::Range(lo, hi) => Some(format!(
            "(and (bvuge k (_ bv{} {width})) (bvule k (_ bv{} {width})))",
            lo & mask,
            hi & mask
        )),
        Guard::Pow2 => Some(format!(
            "(and (bvult k_shift (_ bv{width} {width})) (= k (bvshl (_ bv1 {width}) k_shift)))"
        )),
    }
}

pub fn expr_to_smt2(expr: &Expr, default_width: u32, target_width: u32) -> String {
    match expr {
        Expr::Var(v) => v.clone(),
        Expr::Lit(c) => format!("(_ bv{} {target_width})", *c & width_mask(target_width)),
        Expr::Extract { hi, lo, expr } => {
            let iw = expr.infer_width(default_width);
            let inner = expr_to_smt2(expr, default_width, iw);
            format!("((_ extract {hi} {lo}) {inner})")
        }
        Expr::Concat(hi, lo) => {
            let hw = hi.infer_width(default_width);
            let lw = lo.infer_width(default_width);
            let hs = expr_to_smt2(hi, default_width, hw);
            let ls = expr_to_smt2(lo, default_width, lw);
            format!("(concat {hs} {ls})")
        }
        Expr::ZeroExt { extra, expr } => {
            let iw = expr.infer_width(default_width);
            let inner = expr_to_smt2(expr, default_width, iw);
            format!("((_ zero_extend {extra}) {inner})")
        }
        Expr::SignExt { extra, expr } => {
            let iw = expr.infer_width(default_width);
            let inner = expr_to_smt2(expr, default_width, iw);
            format!("((_ sign_extend {extra}) {inner})")
        }
        Expr::Bin(op, a, b) => {
            let w = target_width;
            let mask = width_mask(w);
            let asmt = expr_to_smt2(a, default_width, w);
            let bsmt = expr_to_smt2(b, default_width, w);
            match op {
                Op::Add => format!("(bvadd {asmt} {bsmt})"),
                Op::Sub => format!("(bvsub {asmt} {bsmt})"),
                Op::Mul => format!("(bvmul {asmt} {bsmt})"),
                Op::UDiv => format!("(bvudiv {asmt} {bsmt})"),
                Op::URem => format!("(bvurem {asmt} {bsmt})"),
                Op::And => format!("(bvand {asmt} {bsmt})"),
                Op::Or => format!("(bvor {asmt} {bsmt})"),
                Op::Xor => format!("(bvxor {asmt} {bsmt})"),
                Op::Shl => {
                    if w.is_power_of_two() {
                        format!("(bvshl {asmt} (bvand {bsmt} (_ bv{} {w})))", w - 1)
                    } else {
                        format!("(bvshl {asmt} {bsmt})")
                    }
                }
                Op::Shr => {
                    if w.is_power_of_two() {
                        format!("(bvlshr {asmt} (bvand {bsmt} (_ bv{} {w})))", w - 1)
                    } else {
                        format!("(bvlshr {asmt} {bsmt})")
                    }
                }
                Op::Ashr => {
                    if w.is_power_of_two() {
                        format!("(bvashr {asmt} (bvand {bsmt} (_ bv{} {w})))", w - 1)
                    } else {
                        format!("(bvashr {asmt} {bsmt})")
                    }
                }
                Op::Min => format!("(let ((_a {asmt}) (_b {bsmt})) (ite (bvult _a _b) _a _b))"),
                Op::Max => format!("(let ((_a {asmt}) (_b {bsmt})) (ite (bvugt _a _b) _a _b))"),
                Op::SatAdd => format!(
                    "(let ((_a {asmt}) (_b {bsmt})) (let ((_s (bvadd _a _b))) (ite (bvult _s _a) (_ bv{mask} {w}) _s)))"
                ),
                Op::SatSub => format!(
                    "(let ((_a {asmt}) (_b {bsmt})) (ite (bvult _a _b) (_ bv0 {w}) (bvsub _a _b)))"
                ),
                Op::Eq => format!("(ite (= {asmt} {bsmt}) (_ bv1 {w}) (_ bv0 {w}))"),
                Op::Uge => format!("(ite (bvuge {asmt} {bsmt}) (_ bv1 {w}) (_ bv0 {w}))"),
                Op::Slt => format!("(ite (bvslt {asmt} {bsmt}) (_ bv1 {w}) (_ bv0 {w}))"),
            }
        }
    }
}

/// Pure-Rust SHA-256 hex digest (zero external crates) for pinning `.smt2` obligations.
pub fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];

    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut hex = String::with_capacity(64);
    for word in h {
        let _ = write!(hex, "{word:08x}");
    }
    hex
}
