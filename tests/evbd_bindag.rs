//! Integration tests for native `EVBD` v1 binary-DAG decoding, direct-to-AXIG solving,
//! `emit_cuts` / `cut_plan` soundness, `--serve-bin` (Mode A pipe framing + Mode B Linux
//! `memfd` `SCM_RIGHTS`), and `--serve` `"cmd": "solve_bindag"`.

use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

use pare_bv_sat::bindag::*;
use pare_bv_sat::json_cli::{Json, parse_json};
use pare_bv_sat::sat::SolveStatus;
use pare_bv_sat::smt2_parser::{CutPlanOptions, ModelVal, solve_smt2};

#[test]
fn evbd_all_bool_and_bv_opcodes_parity() {
    // 1. Boolean opcodes: TRUE, FALSE, NOT, AND, OR, XOR, IMPLIES, EQ, DISTINCT, ITE
    {
        let mut b = EvbdBuilder::new();
        let p = b.sym_bool("p");
        let q = b.sym_bool("q");
        let t = b.bool_const(true);
        let f = b.bool_const(false);
        let not_p = b.unary(OP_NOT, SORT_BOOL, 1, p, 0);
        let not_q = b.unary(OP_NOT, SORT_BOOL, 1, q, 0);
        let not_f = b.unary(OP_NOT, SORT_BOOL, 1, f, 0);
        let imp = b.binary(OP_IMPLIES, SORT_BOOL, 1, p, q);
        let or_alt = b.binary(OP_OR, SORT_BOOL, 1, not_p, q);
        let eq_imp = b.binary(OP_EQ, SORT_BOOL, 1, imp, or_alt);
        let xor_pq = b.binary(OP_XOR, SORT_BOOL, 1, p, q);
        let ite_xor = b.nary(OP_ITE, SORT_BOOL, 1, 0, &[p, not_q, q]);
        let eq_xor = b.binary(OP_EQ, SORT_BOOL, 1, xor_pq, ite_xor);
        let both = b.nary(OP_AND, SORT_BOOL, 1, 0, &[eq_imp, eq_xor, t, not_f]);
        let bad = b.unary(OP_NOT, SORT_BOOL, 1, both, 0);
        let slab = b.finish(&[bad]);
        assert_eq!(solve_evbd(&slab, 5000, false, true).unwrap().status, SolveStatus::Unsat);
    }

    // 2. Exhaustive BV arithmetic, bitwise, nand/nor/xnor/comp, shifts, signed/unsigned comparisons,
    //    concat, extract, zero_ext, sign_ext, rotate_left/right, repeat, bvredor/bvredand,
    //    ext_rotate_left/right (power-of-two width 8 AND non-power-of-two width 5!).
    {
        let mut b = EvbdBuilder::new();
        let x = b.sym_bv("x", 8);
        let y = b.sym_bv("y", 8);
        let one = b.bv_u64(1, 8);
        let zero = b.bv_u64(0, 8);
        let all1 = b.bv_u64(0xFF, 8);
        let d = b.binary(OP_BOR, SORT_BV, 8, y, one); // d >= 1

        // (a / d) * d + (a % d) == a
        let uq = b.binary(OP_BUDIV, SORT_BV, 8, x, d);
        let ur = b.binary(OP_BUREM, SORT_BV, 8, x, d);
        let umul = b.binary(OP_BMUL, SORT_BV, 8, uq, d);
        let urec = b.binary(OP_BADD, SORT_BV, 8, umul, ur);
        let u_bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, urec, x);

        // bvsdiv/bvsrem/bvsmod consistency: bvsdiv(x, d)*d + bvsrem(x, d) == x
        let sq = b.binary(OP_BSDIV, SORT_BV, 8, x, d);
        let sr = b.binary(OP_BSREM, SORT_BV, 8, x, d);
        let smul = b.binary(OP_BMUL, SORT_BV, 8, sq, d);
        let srec = b.binary(OP_BADD, SORT_BV, 8, smul, sr);
        let s_bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, srec, x);

        // bvsmod(x, 1) == 0
        let sm1 = b.binary(OP_BSMOD, SORT_BV, 8, x, one);
        let sm_bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, sm1, zero);

        // De Morgan / nand / nor / xnor / neg / sub / bcomp
        let nand = b.binary(OP_BNAND, SORT_BV, 8, x, y);
        let and_xy = b.binary(OP_BAND, SORT_BV, 8, x, y);
        let not_and = b.unary(OP_BNOT, SORT_BV, 8, and_xy, 0);
        let nand_bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, nand, not_and);

        let nor = b.binary(OP_BNOR, SORT_BV, 8, x, y);
        let or_xy = b.binary(OP_BOR, SORT_BV, 8, x, y);
        let not_or = b.unary(OP_BNOT, SORT_BV, 8, or_xy, 0);
        let nor_bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, nor, not_or);

        let xnor = b.binary(OP_BXNOR, SORT_BV, 8, x, y);
        let xor_xy = b.binary(OP_BXOR, SORT_BV, 8, x, y);
        let not_xor = b.unary(OP_BNOT, SORT_BV, 8, xor_xy, 0);
        let xnor_bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, xnor, not_xor);

        let neg_x = b.unary(OP_BNEG, SORT_BV, 8, x, 0);
        let sub_0_x = b.binary(OP_BSUB, SORT_BV, 8, zero, x);
        let neg_bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, neg_x, sub_0_x);

        let cmp_xx = b.binary(OP_BCOMP, SORT_BV, 1, x, x);
        let bv1_1 = b.bv_u64(1, 1);
        let cmp_bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, cmp_xx, bv1_1);

        // bvredor(x) == ~bvcomp(x, 0), bvredand(x) == bvcomp(x, 0xFF)
        let redor = b.unary(OP_BREDOR, SORT_BV, 1, x, 0);
        let is_zero = b.binary(OP_BCOMP, SORT_BV, 1, x, zero);
        let not_zero = b.unary(OP_BNOT, SORT_BV, 1, is_zero, 0);
        let redor_bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, redor, not_zero);

        let redand = b.unary(OP_BREDAND, SORT_BV, 1, x, 0);
        let is_all1 = b.binary(OP_BCOMP, SORT_BV, 1, x, all1);
        let redand_bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, redand, is_all1);

        // Constant rotates, dynamic ext_rotate_left/right inverse, shift overflow
        let rl3 = b.unary(OP_ROTATE_LEFT, SORT_BV, 8, x, 3);
        let rr3 = b.unary(OP_ROTATE_RIGHT, SORT_BV, 8, rl3, 3);
        let rot_bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, rr3, x);

        let erl = b.binary(OP_EXT_ROTATE_LEFT, SORT_BV, 8, x, y);
        let err = b.binary(OP_EXT_ROTATE_RIGHT, SORT_BV, 8, erl, y);
        let erot8_bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, err, x);

        // Non-power-of-two width 5 dynamic rotate!
        let a5 = b.sym_bv("a5", 5);
        let s5 = b.sym_bv("s5", 5);
        let erl5 = b.binary(OP_EXT_ROTATE_LEFT, SORT_BV, 5, a5, s5);
        let err5 = b.binary(OP_EXT_ROTATE_RIGHT, SORT_BV, 5, erl5, s5);
        let erot5_bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, err5, a5);

        // Shifts + comparisons
        let c8 = b.bv_u64(8, 8);
        let shl_ovf = b.binary(OP_BSHL, SORT_BV, 8, x, c8);
        let lshr_ovf = b.binary(OP_BLSHR, SORT_BV, 8, x, c8);
        let ashr_ovf = b.binary(OP_BASHR, SORT_BV, 8, x, c8);
        let x_neg = b.binary(OP_SLT, SORT_BOOL, 1, x, zero);
        let sign_fill = b.nary(OP_ITE, SORT_BV, 8, 0, &[x_neg, all1, zero]);
        let shl_ne = b.binary(OP_DISTINCT, SORT_BOOL, 1, shl_ovf, zero);
        let lshr_ne = b.binary(OP_DISTINCT, SORT_BOOL, 1, lshr_ovf, zero);
        let ashr_ne = b.binary(OP_DISTINCT, SORT_BOOL, 1, ashr_ovf, sign_fill);
        let sh_bad = b.nary(OP_OR, SORT_BOOL, 1, 0, &[shl_ne, lshr_ne, ashr_ne]);

        // Extract, concat, zero_ext, sign_ext, repeat
        let hi4 = b.unary(OP_EXTRACT, SORT_BV, 4, x, (7 << 16) | 4);
        let lo4 = b.unary(OP_EXTRACT, SORT_BV, 4, x, (3 << 16) | 0);
        let recon = b.binary(OP_CONCAT, SORT_BV, 8, hi4, lo4);
        let cat_bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, recon, x);

        let zx = b.unary(OP_ZERO_EXT, SORT_BV, 16, x, 8);
        let sx = b.unary(OP_SIGN_EXT, SORT_BV, 16, x, 8);
        let rep2 = b.unary(OP_REPEAT, SORT_BV, 16, x, 2);
        let zx_lo = b.unary(OP_EXTRACT, SORT_BV, 8, zx, (7 << 16) | 0);
        let sx_lo = b.unary(OP_EXTRACT, SORT_BV, 8, sx, (7 << 16) | 0);
        let rep_hi = b.unary(OP_EXTRACT, SORT_BV, 8, rep2, (15 << 16) | 8);
        let zx_ne = b.binary(OP_DISTINCT, SORT_BOOL, 1, zx_lo, x);
        let sx_ne = b.binary(OP_DISTINCT, SORT_BOOL, 1, sx_lo, x);
        let rep_ne = b.binary(OP_DISTINCT, SORT_BOOL, 1, rep_hi, x);
        let ext_bad = b.nary(OP_OR, SORT_BOOL, 1, 0, &[zx_ne, sx_ne, rep_ne]);

        // All 8 comparison opcodes: ult/ule/ugt/uge and slt/sle/sgt/sge duality
        let ult_xy = b.binary(OP_ULT, SORT_BOOL, 1, x, y);
        let uge_xy = b.binary(OP_UGEQ, SORT_BOOL, 1, x, y);
        let ule_xy = b.binary(OP_ULEQ, SORT_BOOL, 1, x, y);
        let ugt_xy = b.binary(OP_UGT, SORT_BOOL, 1, x, y);
        let slt_xy = b.binary(OP_SLT, SORT_BOOL, 1, x, y);
        let sge_xy = b.binary(OP_SGEQ, SORT_BOOL, 1, x, y);
        let sle_xy = b.binary(OP_SLEQ, SORT_BOOL, 1, x, y);
        let sgt_xy = b.binary(OP_SGT, SORT_BOOL, 1, x, y);
        let d1 = b.binary(OP_EQ, SORT_BOOL, 1, ult_xy, uge_xy);
        let d2 = b.binary(OP_EQ, SORT_BOOL, 1, ule_xy, ugt_xy);
        let d3 = b.binary(OP_EQ, SORT_BOOL, 1, slt_xy, sge_xy);
        let d4 = b.binary(OP_EQ, SORT_BOOL, 1, sle_xy, sgt_xy);
        let cmp_dual_bad = b.nary(OP_OR, SORT_BOOL, 1, 0, &[d1, d2, d3, d4]);

        let any_bad = b.nary(
            OP_OR,
            SORT_BOOL,
            1,
            0,
            &[
                u_bad, s_bad, sm_bad, nand_bad, nor_bad, xnor_bad, neg_bad, cmp_bad, redor_bad,
                redand_bad, rot_bad, erot8_bad, erot5_bad, sh_bad, cat_bad, ext_bad, cmp_dual_bad,
            ],
        );
        let slab = b.finish(&[any_bad]);
        let res = solve_evbd(&slab, 10_000, false, true).unwrap();
        assert_eq!(res.status, SolveStatus::Unsat);
    }
}

#[test]
fn evbd_wide_constants_and_extended_arity_63_plus() {
    // 1. >64-bit constants: inline OP_BNUM (width=128, val=1) + trimmed OP_BNUM_WIDE (width=128, val=1<<80)
    let mut b = EvbdBuilder::new();
    let x128 = b.sym_bv("wide_x", 128);
    let c1_128 = b.bv_u64(1, 128);
    let mut bytes_1_shl_80 = [0u8; 11];
    bytes_1_shl_80[10] = 1; // 1 << 80 (minimal LE bytes!)
    let c_pow80 = b.bv_wide(&bytes_1_shl_80, 128);
    let target = b.binary(OP_BOR, SORT_BV, 128, c1_128, c_pow80);
    let eq = b.binary(OP_EQ, SORT_BOOL, 1, x128, target);
    let slab = b.finish(&[eq]);

    let res = solve_evbd(&slab, 5000, true, true).unwrap();
    assert_eq!(res.status, SolveStatus::Sat);
    let ModelVal::BvHex(ref hex) = res.model["wide_x"] else {
        panic!("expected BvHex model");
    };
    assert_eq!(hex, "0x00000000000100000000000000000001");

    // 2. Extended arity (>= 63 args triggers ARITY_EXT = 63 path): 70-way OP_AND!
    let mut b2 = EvbdBuilder::new();
    let mut eqs = Vec::new();
    for i in 0..70u64 {
        let v = b2.sym_bv(&format!("v{i}"), 8);
        let c = b2.bv_u64(i, 8);
        eqs.push(b2.binary(OP_EQ, SORT_BOOL, 1, v, c));
    }
    let big_and = b2.nary(OP_AND, SORT_BOOL, 1, 0, &eqs);
    let slab2 = b2.finish(&[big_and]);
    let res2 = solve_evbd(&slab2, 5000, true, true).unwrap();
    assert_eq!(res2.status, SolveStatus::Sat);
    assert_eq!(res2.model.len(), 70);
    let ModelVal::BvHex(ref h69) = res2.model["v69"] else {
        panic!("expected v69");
    };
    assert_eq!(h69, "0x45"); // 69 == 0x45
}

#[test]
fn evbd_qf_abv_and_qf_ufbv_lazy_ackermann() {
    // QF_ABV: read-over-write + lazy congruence on two reads of same base array at equal indices
    let mut b = EvbdBuilder::new();
    let arr = b.sym_array("mem", 32, 8);
    let i = b.sym_bv("i", 32);
    let j = b.sym_bv("j", 32);
    let v = b.sym_bv("v", 8);
    let st = b.nary(OP_STORE, SORT_ARRAY, 32, 8, &[arr, i, v]);
    let r_hit = b.binary(OP_SELECT, SORT_BV, 8, st, i);
    // select(store(mem, i, v), i) != v  --> UNSAT immediately!
    let bad_row = b.binary(OP_DISTINCT, SORT_BOOL, 1, r_hit, v);
    assert_eq!(
        solve_evbd(&b.finish(&[bad_row]), 5000, false, true).unwrap().status,
        SolveStatus::Unsat
    );

    // Lazy congruence: i == j && select(mem, i) != select(mem, j) --> UNSAT!
    let r1 = b.binary(OP_SELECT, SORT_BV, 8, arr, i);
    let r2 = b.binary(OP_SELECT, SORT_BV, 8, arr, j);
    let eq_ij = b.binary(OP_EQ, SORT_BOOL, 1, i, j);
    let ne_r = b.binary(OP_DISTINCT, SORT_BOOL, 1, r1, r2);
    assert_eq!(
        solve_evbd(&b.finish(&[eq_ij, ne_r]), 5000, false, true).unwrap().status,
        SolveStatus::Unsat
    );

    // QF_UFBV: a == b && f(a, c) != f(b, c) --> UNSAT; without a == b --> SAT!
    let mut bu = EvbdBuilder::new();
    let a = bu.sym_bv("a", 32);
    let bvar = bu.sym_bv("b", 32);
    let c = bu.sym_bv("c", 8);
    let f_ac = bu.uf_app("my_uf", SORT_BV, 16, &[a, c]);
    let f_bc = bu.uf_app("my_uf", SORT_BV, 16, &[bvar, c]);
    let eq_ab = bu.binary(OP_EQ, SORT_BOOL, 1, a, bvar);
    let ne_f = bu.binary(OP_DISTINCT, SORT_BOOL, 1, f_ac, f_bc);
    assert_eq!(
        solve_evbd(&bu.finish(&[eq_ab, ne_f]), 5000, false, true)
            .unwrap()
            .status,
        SolveStatus::Unsat
    );
    let sat_uf = solve_evbd(&bu.finish(&[ne_f]), 5000, true, true).unwrap();
    assert_eq!(sat_uf.status, SolveStatus::Sat);
    assert_ne!(
        match &sat_uf.model["a"] {
            ModelVal::BvHex(s) => s.as_str(),
            _ => "",
        },
        match &sat_uf.model["b"] {
            ModelVal::BvHex(s) => s.as_str(),
            _ => "",
        }
    );

    // Graceful Unknown on unsupported array extensionality (= mem1 mem2)
    let mut be = EvbdBuilder::new();
    let m1 = be.sym_array("m1", 32, 8);
    let m2 = be.sym_array("m2", 32, 8);
    let eq_m = be.binary(OP_EQ, SORT_BOOL, 1, m1, m2);
    let unk = solve_evbd(&be.finish(&[eq_m]), 5000, false, true).unwrap();
    assert_eq!(unk.status, SolveStatus::Unknown);
    assert!(unk.reason.as_deref().unwrap_or("").contains("extensionality"));
}

#[test]
fn evbd_precondition_bounds_and_emit_cuts_cut_plan_sound() {
    // 1. Precondition interval bounds: base <= 0x1000 && len <= 0x100 => !(base + len < base)
    let mut bp = EvbdBuilder::new();
    let base = bp.sym_bv("base", 64);
    let len = bp.sym_bv("len", 64);
    let c1000 = bp.bv_u64(0x1000, 64);
    let c100 = bp.bv_u64(0x100, 64);
    let c0 = bp.bv_u64(0, 64);
    let g1 = bp.binary(OP_ULEQ, SORT_BOOL, 1, base, c1000);
    let g2 = bp.binary(OP_ULEQ, SORT_BOOL, 1, len, c100);
    let sum = bp.binary(OP_BADD, SORT_BV, 64, base, len);
    let wrap = bp.binary(OP_ULT, SORT_BOOL, 1, sum, base);
    let single_root = bp.nary(OP_AND, SORT_BOOL, 1, 0, &[g1, g2, wrap]);
    let res = solve_evbd(&bp.finish(&[single_root]), 5000, false, true).unwrap();
    assert_eq!(res.status, SolveStatus::Unsat);

    // SAT check with precondition bounds: model MUST still obey base <= 0x1000!
    let nonzero = bp.binary(OP_UGT, SORT_BOOL, 1, base, c0);
    let sat_root = bp.nary(OP_AND, SORT_BOOL, 1, 0, &[g1, nonzero]);
    let sat_res = solve_evbd(&bp.finish(&[sat_root]), 5000, true, true).unwrap();
    assert_eq!(sat_res.status, SolveStatus::Sat);
    let ModelVal::BvHex(ref bh) = sat_res.model["base"] else {
        panic!("missing base model");
    };
    let bval = u64::from_str_radix(bh.trim_start_matches("0x"), 16).unwrap();
    assert!(bval >= 1 && bval <= 0x1000, "model base={bval:#x} violated precondition");

    // 2. 256-bit 8x32-bit SIMD miter with `emit_cuts = true`: verify every emitted `cut_plan`
    //    script independently passes `solve_smt2` as UNSAT!
    let mut bm = EvbdBuilder::new();
    let ymm_a = bm.sym_bv("ymm_a", 256);
    let ymm_b = bm.sym_bv("ymm_b", 256);
    let ymm_k = bm.sym_bv("ymm_k", 256);
    let z32 = bm.bv_u64(0, 32);
    let f32 = bm.bv_u64(0xFFFF_FFFF, 32);
    let mut old_lanes = Vec::new();
    let mut new_lanes = Vec::new();
    for lane in 0..8u32 {
        let lo = lane * 32;
        let hi = lo + 31;
        let ext = (hi << 16) | lo;
        let a = bm.unary(OP_EXTRACT, SORT_BV, 32, ymm_a, ext);
        let b = bm.unary(OP_EXTRACT, SORT_BV, 32, ymm_b, ext);
        let k = bm.unary(OP_EXTRACT, SORT_BV, 32, ymm_k, ext);
        // old: min(sat_add(a, sat_sub(b, a)), k)
        let lt_ba = bm.binary(OP_ULT, SORT_BOOL, 1, b, a);
        let sub_ba = bm.binary(OP_BSUB, SORT_BV, 32, b, a);
        let ssub = bm.nary(OP_ITE, SORT_BV, 32, 0, &[lt_ba, z32, sub_ba]);
        let sum = bm.binary(OP_BADD, SORT_BV, 32, a, ssub);
        let ovf = bm.binary(OP_ULT, SORT_BOOL, 1, sum, a);
        let sadd = bm.nary(OP_ITE, SORT_BV, 32, 0, &[ovf, f32, sum]);
        let lt_sk = bm.binary(OP_ULT, SORT_BOOL, 1, sadd, k);
        let ol = bm.nary(OP_ITE, SORT_BV, 32, 0, &[lt_sk, sadd, k]);
        // new: min(max(a, b), k)
        let gt_ab = bm.binary(OP_UGT, SORT_BOOL, 1, a, b);
        let mx = bm.nary(OP_ITE, SORT_BV, 32, 0, &[gt_ab, a, b]);
        let lt_mk = bm.binary(OP_ULT, SORT_BOOL, 1, mx, k);
        let nl = bm.nary(OP_ITE, SORT_BV, 32, 0, &[lt_mk, mx, k]);
        old_lanes.push(ol);
        new_lanes.push(nl);
    }
    old_lanes.reverse();
    new_lanes.reverse();
    let old_ymm = bm.nary(OP_CONCAT, SORT_BV, 256, 0, &old_lanes);
    let new_ymm = bm.nary(OP_CONCAT, SORT_BV, 256, 0, &new_lanes);
    let ne = bm.binary(OP_DISTINCT, SORT_BOOL, 1, old_ymm, new_ymm);
    // Also add an unreferenced dead node to exercise dead-node COI slicing!
    let _dead = bm.binary(OP_BXOR, SORT_BV, 256, ymm_a, ymm_b);
    let slab = bm.finish(&[ne]);

    let res = solve_evbd_with_options(
        &slab,
        5000,
        false,
        true,
        true,
        1,
        CutPlanOptions {
            coalesce_lane_group: 2,
            coalesce_max_steps: 0,
            ..CutPlanOptions::default()
        },
    )
    .unwrap();
    assert_eq!(res.status, SolveStatus::Unsat);
    assert_eq!(res.dead_defs_sliced, 1);
    assert!(
        !res.cuts.is_empty(),
        "expected untrusted cut lemmas on 8-lane SIMD miter"
    );
    assert!(
        !res.cut_plan.is_empty(),
        "expected self-contained SMT-LIB2 cut_plan from EVBD miter"
    );
    for (idx, script) in res.cut_plan.iter().enumerate() {
        let check = solve_smt2(script, 5000, false, true).unwrap();
        assert_eq!(
            check.status,
            SolveStatus::Unsat,
            "EVBD cut_plan script {idx} failed independent verification:\n{script}"
        );
    }
}

#[test]
fn cli_serve_bin_mode_a_and_serve_solve_bindag_end_to_end() {
    let bin = env!("CARGO_BIN_EXE_pare-bv-sat");

    // 1. `--version`
    let ver = Command::new(bin).arg("--version").output().unwrap();
    assert!(ver.status.success());
    let ver_str = String::from_utf8_lossy(&ver.stdout);
    assert!(ver_str.contains("+evbd"), "unexpected --version output: {ver_str}");

    // Build SAT and UNSAT EVBD slabs
    let mut b_sat = EvbdBuilder::new();
    let x = b_sat.sym_bv("target_x", 32);
    let deadbeef = b_sat.bv_u64(0xDEAD_BEEF, 32);
    let eq = b_sat.binary(OP_EQ, SORT_BOOL, 1, x, deadbeef);
    let slab_sat = b_sat.finish(&[eq]);

    let mut b_unsat = EvbdBuilder::new();
    let a = b_unsat.sym_bv("a", 64);
    let b = b_unsat.sym_bv("b", 64);
    let lhs = b_unsat.binary(OP_BADD, SORT_BV, 64, a, b);
    let rhs = b_unsat.binary(OP_BADD, SORT_BV, 64, b, a);
    let ne = b_unsat.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, rhs);
    let slab_unsat = b_unsat.finish(&[ne]);

    // Write `slab_unsat` to a temp file for `M <path>` and `solve_bindag` path tests.
    let tmp_path = std::env::temp_dir().join(format!(
        "pare_evbd_test_{}.evbd",
        std::process::id()
    ));
    std::fs::write(&tmp_path, &slab_unsat).unwrap();

    // 2. `--serve-bin --threads 1`: Mode A (`B ...`), malformed recovery, `M <path>`, and NDJSON `ping`!
    let mut child = Command::new(bin)
        .args(["--serve-bin", "--threads", "1"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();

    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let mut line = String::new();

    // Req 1: NDJSON ping
    writeln!(stdin, "{{\"cmd\":\"ping\"}}").unwrap();
    stdin.flush().unwrap();
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j1 = parse_json(&line).unwrap();
    assert_eq!(j1.as_obj().unwrap().get("ok"), Some(&Json::Bool(true)));
    assert_eq!(j1.as_obj().unwrap().get("evbd_v1"), Some(&Json::Bool(true)));
    assert_eq!(
        j1.as_obj().unwrap().get("cut_plan_hard_cap"),
        Some(&Json::Bool(true))
    );

    // Req 2: Mode A SAT with model (flags = 0x03 = produce_model | fraig)
    write!(stdin, "B {} 5000 03\n", slab_sat.len()).unwrap();
    stdin.write_all(&slab_sat).unwrap();
    stdin.flush().unwrap();
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j2 = parse_json(&line).unwrap();
    let obj2 = j2.as_obj().unwrap();
    assert_eq!(obj2.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(obj2.get("status"), Some(&Json::Str("sat".to_string())));
    let m2 = obj2.get("model").unwrap().as_obj().unwrap();
    assert_eq!(m2.get("target_x"), Some(&Json::Str("0xdeadbeef".to_string())));

    // Req 3: Malformed EVBD slab -> clean `ok:false`, persistent server stays in sync!
    let mut corrupt = slab_unsat.clone();
    corrupt[48] ^= 0xFF;
    write!(stdin, "B {} 5000 02\n", corrupt.len()).unwrap();
    stdin.write_all(&corrupt).unwrap();
    stdin.flush().unwrap();
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j3 = parse_json(&line).unwrap();
    assert_eq!(j3.as_obj().unwrap().get("ok"), Some(&Json::Bool(false)));

    // Req 4: Mode A UNSAT right after corrupt slab (verifies framing stayed synced!)
    write!(stdin, "B {} 5000 02\n", slab_unsat.len()).unwrap();
    stdin.write_all(&slab_unsat).unwrap();
    stdin.flush().unwrap();
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j4 = parse_json(&line).unwrap();
    assert_eq!(j4.as_obj().unwrap().get("ok"), Some(&Json::Bool(true)));
    assert_eq!(j4.as_obj().unwrap().get("status"), Some(&Json::Str("unsat".to_string())));

    // Req 5: Mode A `M <path>` framing
    writeln!(stdin, "M {} 5000 02", tmp_path.display()).unwrap();
    stdin.flush().unwrap();
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j5 = parse_json(&line).unwrap();
    assert_eq!(j5.as_obj().unwrap().get("ok"), Some(&Json::Bool(true)));
    assert_eq!(j5.as_obj().unwrap().get("status"), Some(&Json::Str("unsat".to_string())));

    // Req 6: `--serve` NDJSON `solve_bindag` via `path` and `evbd_hex`
    let hex_sat: String = slab_sat.iter().map(|b| format!("{b:02x}")).collect();
    writeln!(
        stdin,
        "{{\"cmd\":\"solve_bindag\",\"evbd_hex\":\"{hex_sat}\",\"timeout_ms\":5000,\"produce_model\":true,\"req_id\":77}}"
    )
    .unwrap();
    writeln!(
        stdin,
        "{{\"cmd\":\"solve_bindag\",\"path\":\"{}\",\"timeout_ms\":5000,\"req_id\":78}}",
        tmp_path.display()
    )
    .unwrap();
    stdin.flush().unwrap();
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j6 = parse_json(&line).unwrap();
    assert_eq!(j6.as_obj().unwrap().get("status"), Some(&Json::Str("sat".to_string())));
    assert_eq!(j6.as_obj().unwrap().get("req_id"), Some(&Json::Int(77)));

    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j7 = parse_json(&line).unwrap();
    assert_eq!(j7.as_obj().unwrap().get("status"), Some(&Json::Str("unsat".to_string())));
    assert_eq!(j7.as_obj().unwrap().get("req_id"), Some(&Json::Int(78)));

    drop(stdin);
    let status = child.wait().unwrap();
    let _ = std::fs::remove_file(&tmp_path);
    assert!(status.success());
}

#[cfg(target_os = "linux")]
#[test]
fn cli_serve_bin_mode_b_memfd_scm_rights_end_to_end() {
    use std::ffi::{c_char, c_int, c_uint, c_void};
    use std::os::unix::process::CommandExt;

    const AF_UNIX: c_int = 1;
    const SOCK_STREAM: c_int = 1;
    const SOCK_CLOEXEC: c_int = 0x80000;
    const SOL_SOCKET: c_int = 1;
    const SCM_RIGHTS: c_int = 1;
    const MFD_CLOEXEC: c_uint = 0x0001;
    const F_SETFD: c_int = 2;

    #[repr(C)]
    struct IoVec {
        iov_base: *mut c_void,
        iov_len: usize,
    }
    #[repr(C)]
    struct MsgHdr {
        msg_name: *mut c_void,
        msg_namelen: u32,
        msg_iov: *mut IoVec,
        msg_iovlen: usize,
        msg_control: *mut c_void,
        msg_controllen: usize,
        msg_flags: c_int,
    }
    #[repr(C)]
    struct CMsgHdr {
        cmsg_len: usize,
        cmsg_level: c_int,
        cmsg_type: c_int,
    }

    unsafe extern "C" {
        fn socketpair(domain: c_int, ty: c_int, protocol: c_int, sv: *mut c_int) -> c_int;
        fn memfd_create(name: *const c_char, flags: c_uint) -> c_int;
        fn write(fd: c_int, buf: *const c_void, count: usize) -> isize;
        fn lseek(fd: c_int, offset: i64, whence: c_int) -> i64;
        fn sendmsg(sockfd: c_int, msg: *const MsgHdr, flags: c_int) -> isize;
        fn fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
        fn close(fd: c_int) -> c_int;
    }

    let make_memfd = |slab: &[u8]| -> c_int {
        let fd = unsafe { memfd_create(c"test_evbd".as_ptr(), MFD_CLOEXEC) };
        assert!(fd >= 0, "memfd_create failed");
        let mut off = 0usize;
        while off < slab.len() {
            let n = unsafe { write(fd, slab[off..].as_ptr().cast(), slab.len() - off) };
            assert!(n > 0);
            off += n as usize;
        }
        assert_eq!(unsafe { lseek(fd, 0, 0) }, 0);
        fd
    };

    let send_req = |sock: c_int, memfd: c_int, slab_len: usize, timeout_ms: u32, flags: u32, req_id: u32| {
        let mut hdr = [0u8; 16];
        hdr[0..4].copy_from_slice(&(slab_len as u32).to_le_bytes());
        hdr[4..8].copy_from_slice(&timeout_ms.to_le_bytes());
        hdr[8..12].copy_from_slice(&flags.to_le_bytes());
        hdr[12..16].copy_from_slice(&req_id.to_le_bytes());
        let mut iov = IoVec {
            iov_base: hdr.as_mut_ptr().cast(),
            iov_len: 16,
        };
        #[repr(C, align(8))]
        struct Ctrl([u8; 24]);
        let mut ctrl = Ctrl([0u8; 24]);
        let cm = ctrl.0.as_mut_ptr() as *mut CMsgHdr;
        unsafe {
            (*cm).cmsg_len = 20; // CMSG_LEN(sizeof(int)) on 64-bit Linux
            (*cm).cmsg_level = SOL_SOCKET;
            (*cm).cmsg_type = SCM_RIGHTS;
            std::ptr::write_unaligned(ctrl.0.as_mut_ptr().add(16) as *mut c_int, memfd);
        }
        let msg = MsgHdr {
            msg_name: std::ptr::null_mut(),
            msg_namelen: 0,
            msg_iov: &mut iov,
            msg_iovlen: 1,
            msg_control: ctrl.0.as_mut_ptr().cast(),
            msg_controllen: 24,
            msg_flags: 0,
        };
        let n = unsafe { sendmsg(sock, &msg, 0) };
        assert_eq!(n, 16, "sendmsg failed");
    };

    let mut sv = [-1 as c_int; 2];
    assert_eq!(
        unsafe { socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sv.as_mut_ptr()) },
        0
    );
    let parent_sock = sv[0];
    let child_sock = sv[1];

    let bin = env!("CARGO_BIN_EXE_pare-bv-sat");
    let mut cmd = Command::new(bin);
    cmd.args(["--serve-bin", "--threads", "1", "--sock-fd", &child_sock.to_string()])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    unsafe {
        cmd.pre_exec(move || {
            // Ensure `child_sock` is NOT CLOEXEC so the exec'd child inherits it.
            fcntl(child_sock, F_SETFD, 0);
            Ok(())
        });
    }
    let mut child = cmd.spawn().unwrap();
    unsafe {
        close(child_sock);
    }

    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let mut line = String::new();

    // 1. Send SAT query over Mode B `SCM_RIGHTS` memfd!
    let mut b_sat = EvbdBuilder::new();
    let k = b_sat.sym_bv("memfd_k", 64);
    let magic_val = b_sat.bv_u64(0x1122_3344_5566_7788, 64);
    let eq = b_sat.binary(OP_EQ, SORT_BOOL, 1, k, magic_val);
    let slab_sat = b_sat.finish(&[eq]);
    let fd1 = make_memfd(&slab_sat);
    send_req(parent_sock, fd1, slab_sat.len(), 5000, REQ_FLAG_PRODUCE_MODEL | REQ_FLAG_FRAIG, 101);
    unsafe {
        close(fd1);
    }

    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j1 = parse_json(&line).unwrap();
    let o1 = j1.as_obj().unwrap();
    assert_eq!(o1.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(o1.get("req_id"), Some(&Json::Int(101)));
    assert_eq!(o1.get("status"), Some(&Json::Str("sat".to_string())));
    assert_eq!(
        o1.get("model").unwrap().as_obj().unwrap().get("memfd_k"),
        Some(&Json::Str("0x1122334455667788".to_string()))
    );

    // 2. Interleave a Mode A stdin query on the SAME hybrid `--serve-bin --sock-fd` worker!
    let mut b_unsat = EvbdBuilder::new();
    let v = b_unsat.sym_bv("v", 32);
    let ne = b_unsat.binary(OP_DISTINCT, SORT_BOOL, 1, v, v);
    let slab_unsat = b_unsat.finish(&[ne]);
    write!(stdin, "B {} 5000 02 1 0 202\n", slab_unsat.len()).unwrap();
    stdin.write_all(&slab_unsat).unwrap();
    stdin.flush().unwrap();

    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j2 = parse_json(&line).unwrap();
    let o2 = j2.as_obj().unwrap();
    assert_eq!(o2.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(o2.get("req_id"), Some(&Json::Int(202)));
    assert_eq!(o2.get("status"), Some(&Json::Str("unsat".to_string())));

    // 3. Send oversized declared `slab_bytes` > memfd size -> fail-closed (NO SIGBUS!)
    let fd3 = make_memfd(&slab_unsat);
    send_req(parent_sock, fd3, slab_unsat.len() + 4096, 5000, REQ_FLAG_FRAIG, 303);
    unsafe {
        close(fd3);
    }
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j3 = parse_json(&line).unwrap();
    let o3 = j3.as_obj().unwrap();
    assert_eq!(o3.get("ok"), Some(&Json::Bool(false)));
    assert_eq!(o3.get("req_id"), Some(&Json::Int(303)));

    // 4. Close stdin first (simulating DEVNULL), then send one more valid Mode B memfd query!
    drop(stdin);
    let fd4 = make_memfd(&slab_unsat);
    send_req(parent_sock, fd4, slab_unsat.len(), 5000, REQ_FLAG_FRAIG, 404);
    unsafe {
        close(fd4);
    }
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j4 = parse_json(&line).unwrap();
    let o4 = j4.as_obj().unwrap();
    assert_eq!(o4.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(o4.get("req_id"), Some(&Json::Int(404)));
    assert_eq!(o4.get("status"), Some(&Json::Str("unsat".to_string())));

    // Close parent_sock -> worker exits cleanly!
    unsafe {
        close(parent_sock);
    }
    let st = child.wait().unwrap();
    assert!(st.success());
}

fn build_evbd_multistage_blend_slab(lanes: u32, stages: u32) -> Vec<u8> {
    let w_tot = (lanes * 32) as u16;
    let mut b = EvbdBuilder::new();
    let v0 = b.sym_bv("v0", w_tot);
    let v1 = b.sym_bv("v1", w_tot);
    let vm = b.sym_bv("vm", w_tot);
    let mut ol = Vec::with_capacity(lanes as usize);
    let mut nl = Vec::with_capacity(lanes as usize);
    for lane in 0..lanes {
        let lo = lane * 32;
        let hi = lo + 31;
        let ext = (hi << 16) | lo;
        let a = b.unary(OP_EXTRACT, SORT_BV, 32, v0, ext);
        let bb = b.unary(OP_EXTRACT, SORT_BV, 32, v1, ext);
        let m = b.unary(OP_EXTRACT, SORT_BV, 32, vm, ext);
        let not_m = b.unary(OP_BNOT, SORT_BV, 32, m, 0);
        let mut o = a;
        let mut n = a;
        for st in 1..=stages {
            let k = (0x9E37_79B9u64 * (lane as u64 + 1) + 0x7F4A_7C15u64 * st as u64) & 0xFFFF_FFFF;
            let ck = b.bv_u64(k, 32);
            let o1 = b.binary(OP_BAND, SORT_BV, 32, o, not_m);
            let o2 = b.binary(OP_BAND, SORT_BV, 32, bb, m);
            let ob = b.binary(OP_BOR, SORT_BV, 32, o1, o2);
            o = b.binary(OP_BXOR, SORT_BV, 32, ob, ck);

            let n1 = b.binary(OP_BXOR, SORT_BV, 32, n, bb);
            let n2 = b.binary(OP_BAND, SORT_BV, 32, m, n1);
            let nb = b.binary(OP_BXOR, SORT_BV, 32, n, n2);
            n = b.binary(OP_BXOR, SORT_BV, 32, nb, ck);
        }
        ol.push(o);
        nl.push(n);
    }
    ol.reverse();
    nl.reverse();
    let old_v = b.nary(OP_CONCAT, SORT_BV, w_tot, 0, &ol);
    let new_v = b.nary(OP_CONCAT, SORT_BV, w_tot, 0, &nl);
    let ne = b.binary(OP_DISTINCT, SORT_BOOL, 1, old_v, new_v);
    b.finish(&[ne])
}

#[test]
fn evbd_cut_plan_hard_cap_serve_bin_mode_a_and_solve_bindag() {
    let bin = env!("CARGO_BIN_EXE_pare-bv-sat");
    let slab = build_evbd_multistage_blend_slab(4, 24);
    let hex_slab: String = slab.iter().map(|b| format!("{b:02x}")).collect();

    let mut child = Command::new(bin)
        .args(["--serve-bin", "--threads", "1"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();

    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let mut line = String::new();

    // 1. Legacy Mode A frame (3 tail args, no hard cap): produces > 12 steps, `cut_plan_capped: false`
    write!(stdin, "B {} 10000 0x06 4 0 10\n", slab.len()).unwrap();
    stdin.write_all(&slab).unwrap();
    stdin.flush().unwrap();
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j_leg = parse_json(&line).unwrap();
    let o_leg = j_leg.as_obj().unwrap();
    assert_eq!(o_leg.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(o_leg.get("req_id"), Some(&Json::Int(10)));
    assert_eq!(o_leg.get("status"), Some(&Json::Str("unsat".to_string())));
    assert_eq!(o_leg.get("cut_plan_capped"), Some(&Json::Bool(false)));
    let leg_steps = o_leg.get("cut_plan").unwrap().as_array().unwrap().len();
    assert!(leg_steps > 12, "expected > 12 legacy steps, got {leg_steps}");

    // 2. Mode A positional hard cap (`hard_max_cut_steps=10`, `max_cut_plan_bytes=262144`)
    write!(stdin, "B {} 10000 0x06 4 10 11 10 262144\n", slab.len()).unwrap();
    stdin.write_all(&slab).unwrap();
    stdin.flush().unwrap();
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j_pos = parse_json(&line).unwrap();
    let o_pos = j_pos.as_obj().unwrap();
    assert_eq!(o_pos.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(o_pos.get("req_id"), Some(&Json::Int(11)));
    assert_eq!(o_pos.get("status"), Some(&Json::Str("unsat".to_string())));
    assert_eq!(o_pos.get("cut_plan_capped"), Some(&Json::Bool(true)));
    let pos_plan = o_pos.get("cut_plan").unwrap().as_array().unwrap();
    assert!(pos_plan.len() >= 2 && pos_plan.len() <= 10);
    for (idx, step) in pos_plan.iter().enumerate() {
        assert_eq!(
            solve_smt2(step.as_str().unwrap(), 5000, false, true)
                .unwrap()
                .status,
            SolveStatus::Unsat,
            "EVBD Mode A capped step {idx} failed independent check"
        );
    }

    // 3. Mode A `key=value` byte-budget abort (`max_cut_plan_bytes=512`)
    write!(
        stdin,
        "B {} 10000 0x06 4 48 req_id=12 hard_max_cut_steps=10 max_cut_plan_bytes=512\n",
        slab.len()
    )
    .unwrap();
    stdin.write_all(&slab).unwrap();
    stdin.flush().unwrap();
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j_kv = parse_json(&line).unwrap();
    let o_kv = j_kv.as_obj().unwrap();
    assert_eq!(o_kv.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(o_kv.get("req_id"), Some(&Json::Int(12)));
    assert_eq!(o_kv.get("status"), Some(&Json::Str("unsat".to_string())));
    assert_eq!(o_kv.get("cut_plan_capped"), Some(&Json::Bool(true)));
    assert!(o_kv.get("cut_plan").unwrap().as_array().unwrap().is_empty());

    // 4. NDJSON `solve_bindag` with `hard_max_cut_steps=10` and `max_cut_plan_bytes=262144`
    writeln!(
        stdin,
        "{{\"cmd\":\"solve_bindag\",\"evbd_hex\":\"{hex_slab}\",\"timeout_ms\":10000,\"produce_model\":false,\"emit_cuts\":true,\"coalesce_lane_group\":4,\"coalesce_max_steps\":10,\"hard_max_cut_steps\":10,\"max_cut_plan_bytes\":262144,\"req_id\":13}}"
    )
    .unwrap();
    stdin.flush().unwrap();
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j_rpc = parse_json(&line).unwrap();
    let o_rpc = j_rpc.as_obj().unwrap();
    assert_eq!(o_rpc.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(o_rpc.get("req_id"), Some(&Json::Int(13)));
    assert_eq!(o_rpc.get("status"), Some(&Json::Str("unsat".to_string())));
    assert_eq!(o_rpc.get("cut_plan_capped"), Some(&Json::Bool(true)));
    let rpc_plan = o_rpc.get("cut_plan").unwrap().as_array().unwrap();
    assert!(rpc_plan.len() >= 2 && rpc_plan.len() <= 10);

    // 5. Unknown key=value header option fails closed without breaking stream sync!
    write!(stdin, "B {} 5000 0x06 bogus_opt=1\n", slab.len()).unwrap();
    stdin.write_all(&slab).unwrap();
    stdin.flush().unwrap();
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j_bad = parse_json(&line).unwrap();
    assert_eq!(j_bad.as_obj().unwrap().get("ok"), Some(&Json::Bool(false)));

    // Verify stream stayed synced right after the rejected header option
    writeln!(stdin, "{{\"cmd\":\"ping\"}}").unwrap();
    stdin.flush().unwrap();
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j_ping = parse_json(&line).unwrap();
    assert_eq!(j_ping.as_obj().unwrap().get("ok"), Some(&Json::Bool(true)));

    drop(stdin);
    assert!(child.wait().unwrap().success());
}

#[cfg(target_os = "linux")]
#[test]
fn cli_serve_bin_mode_b_memfd_cut_opts_ext_header() {
    use std::ffi::{c_char, c_int, c_uint, c_void};
    use std::os::unix::process::CommandExt;

    const AF_UNIX: c_int = 1;
    const SOCK_STREAM: c_int = 1;
    const SOCK_CLOEXEC: c_int = 0x80000;
    const SOL_SOCKET: c_int = 1;
    const SCM_RIGHTS: c_int = 1;
    const MFD_CLOEXEC: c_uint = 0x0001;
    const F_SETFD: c_int = 2;

    #[repr(C)]
    struct IoVec {
        iov_base: *mut c_void,
        iov_len: usize,
    }
    #[repr(C)]
    struct MsgHdr {
        msg_name: *mut c_void,
        msg_namelen: u32,
        msg_iov: *mut IoVec,
        msg_iovlen: usize,
        msg_control: *mut c_void,
        msg_controllen: usize,
        msg_flags: c_int,
    }
    #[repr(C)]
    struct CMsgHdr {
        cmsg_len: usize,
        cmsg_level: c_int,
        cmsg_type: c_int,
    }

    unsafe extern "C" {
        fn socketpair(domain: c_int, ty: c_int, protocol: c_int, sv: *mut c_int) -> c_int;
        fn memfd_create(name: *const c_char, flags: c_uint) -> c_int;
        fn write(fd: c_int, buf: *const c_void, count: usize) -> isize;
        fn lseek(fd: c_int, offset: i64, whence: c_int) -> i64;
        fn sendmsg(sockfd: c_int, msg: *const MsgHdr, flags: c_int) -> isize;
        fn fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
        fn close(fd: c_int) -> c_int;
    }

    let make_memfd = |slab: &[u8]| -> c_int {
        let fd = unsafe { memfd_create(c"test_evbd_cap".as_ptr(), MFD_CLOEXEC) };
        assert!(fd >= 0);
        let mut off = 0usize;
        while off < slab.len() {
            let n = unsafe { write(fd, slab[off..].as_ptr().cast(), slab.len() - off) };
            assert!(n > 0);
            off += n as usize;
        }
        assert_eq!(unsafe { lseek(fd, 0, 0) }, 0);
        fd
    };

    let send_req_with_ext = |sock: c_int,
                             memfd: c_int,
                             slab_len: usize,
                             timeout_ms: u32,
                             flags: u32,
                             req_id: u32,
                             ext: Option<[u32; 4]>| {
        let mut buf = [0u8; 32];
        buf[0..4].copy_from_slice(&(slab_len as u32).to_le_bytes());
        buf[4..8].copy_from_slice(&timeout_ms.to_le_bytes());
        buf[8..12].copy_from_slice(&flags.to_le_bytes());
        buf[12..16].copy_from_slice(&req_id.to_le_bytes());
        let wire_len = if let Some(e) = ext {
            buf[16..20].copy_from_slice(&e[0].to_le_bytes());
            buf[20..24].copy_from_slice(&e[1].to_le_bytes());
            buf[24..28].copy_from_slice(&e[2].to_le_bytes());
            buf[28..32].copy_from_slice(&e[3].to_le_bytes());
            32
        } else {
            16
        };
        let mut iov = IoVec {
            iov_base: buf.as_mut_ptr().cast(),
            iov_len: wire_len,
        };
        #[repr(C, align(8))]
        struct Ctrl([u8; 24]);
        let mut ctrl = Ctrl([0u8; 24]);
        let cm = ctrl.0.as_mut_ptr() as *mut CMsgHdr;
        unsafe {
            (*cm).cmsg_len = 20;
            (*cm).cmsg_level = SOL_SOCKET;
            (*cm).cmsg_type = SCM_RIGHTS;
            std::ptr::write_unaligned(ctrl.0.as_mut_ptr().add(16) as *mut c_int, memfd);
        }
        let msg = MsgHdr {
            msg_name: std::ptr::null_mut(),
            msg_namelen: 0,
            msg_iov: &mut iov,
            msg_iovlen: 1,
            msg_control: ctrl.0.as_mut_ptr().cast(),
            msg_controllen: 24,
            msg_flags: 0,
        };
        let n = unsafe { sendmsg(sock, &msg, 0) };
        assert_eq!(n as usize, wire_len);
    };

    let mut sv = [-1 as c_int; 2];
    assert_eq!(
        unsafe { socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sv.as_mut_ptr()) },
        0
    );
    let (parent_sock, child_sock) = (sv[0], sv[1]);

    let bin = env!("CARGO_BIN_EXE_pare-bv-sat");
    let mut cmd = Command::new(bin);
    cmd.args(["--serve-bin", "--threads", "1", "--sock-fd", &child_sock.to_string()])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    unsafe {
        cmd.pre_exec(move || {
            fcntl(child_sock, F_SETFD, 0);
            Ok(())
        });
    }
    let mut child = cmd.spawn().unwrap();
    unsafe {
        close(child_sock);
    }

    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let mut line = String::new();
    let slab = build_evbd_multistage_blend_slab(4, 24);

    // 1. Mode B with REQ_FLAG_HAS_CUT_OPTS (32-byte header): hard_max_cut_steps=10, max_cut_plan_bytes=262144
    let fd1 = make_memfd(&slab);
    send_req_with_ext(
        parent_sock,
        fd1,
        slab.len(),
        10_000,
        REQ_FLAG_FRAIG | REQ_FLAG_EMIT_CUTS | REQ_FLAG_HAS_CUT_OPTS,
        501,
        Some([4, 10, 10, 262_144]),
    );
    unsafe {
        close(fd1);
    }
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j1 = parse_json(&line).unwrap();
    let o1 = j1.as_obj().unwrap();
    assert_eq!(o1.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(o1.get("req_id"), Some(&Json::Int(501)));
    assert_eq!(o1.get("cut_plan_capped"), Some(&Json::Bool(true)));
    let p1 = o1.get("cut_plan").unwrap().as_array().unwrap();
    assert!(p1.len() >= 2 && p1.len() <= 10);

    // 2. Mode B byte-budget abort (`max_cut_plan_bytes = 512`)
    let fd2 = make_memfd(&slab);
    send_req_with_ext(
        parent_sock,
        fd2,
        slab.len(),
        10_000,
        REQ_FLAG_FRAIG | REQ_FLAG_EMIT_CUTS | REQ_FLAG_HAS_CUT_OPTS,
        502,
        Some([4, 10, 10, 512]),
    );
    unsafe {
        close(fd2);
    }
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j2 = parse_json(&line).unwrap();
    let o2 = j2.as_obj().unwrap();
    assert_eq!(o2.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(o2.get("req_id"), Some(&Json::Int(502)));
    assert_eq!(o2.get("cut_plan_capped"), Some(&Json::Bool(true)));
    assert!(o2.get("cut_plan").unwrap().as_array().unwrap().is_empty());

    // 3. Legacy 16-byte Mode B header right after (verifies backwards-compatibility & stream sync!)
    let fd3 = make_memfd(&slab);
    send_req_with_ext(
        parent_sock,
        fd3,
        slab.len(),
        10_000,
        REQ_FLAG_FRAIG | REQ_FLAG_EMIT_CUTS,
        503,
        None,
    );
    unsafe {
        close(fd3);
    }
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j3 = parse_json(&line).unwrap();
    let o3 = j3.as_obj().unwrap();
    assert_eq!(o3.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(o3.get("req_id"), Some(&Json::Int(503)));
    assert_eq!(o3.get("cut_plan_capped"), Some(&Json::Bool(false)));
    assert!(o3.get("cut_plan").unwrap().as_array().unwrap().len() > 12);

    unsafe {
        close(parent_sock);
    }
    assert!(child.wait().unwrap().success());
}
