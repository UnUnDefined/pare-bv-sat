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
    crate::lrat::bytes_to_hex(&crate::lrat::sha256_bytes(data))
}
