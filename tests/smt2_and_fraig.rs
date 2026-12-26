//! Comprehensive tests for:
//! - Strict SMT-LIB2 QF_BV shift (`bvshl`, `bvlshr`, `bvashr`) & signed div/rem (`bvsdiv`, `bvsrem`)
//! - Arbitrary widths (`1, 8, 16, 32, 64, 128, 256, 512`) and >64-bit decimal/hex/bin constants
//! - Pare `pare_x86_core/solver.py` flat SSA `define-fun` + `|quoted|` format
//! - GF(2) linear XOR-cone canonicalization (CRC / SIMD parity trees)
//! - FRAIG SAT-sweeping soundness & speedup on multi-lane SIMD miters
//! - Wall-clock `timeout_ms` enforcement & graceful `QF_ABV` array rejection

use pare_bv_sat::sat::SolveStatus;
use pare_bv_sat::smt2_parser::{ModelVal, solve_smt2, solve_smt2_with_cuts};

#[test]
fn smt2_strict_shift_overflow_semantics() {
    // Standard SMT-LIB2: shifting by >= width yields 0 (bvshl/bvlshr) or sign-fill (bvashr)!
    let q_shl = r#"
(set-logic QF_BV)
(declare-fun |x| () (_ BitVec 32))
(declare-fun |s| () (_ BitVec 32))
(assert (bvuge |s| (_ bv32 32)))
(assert (distinct (bvshl |x| |s|) (_ bv0 32)))
(check-sat)
"#;
    assert_eq!(solve_smt2(q_shl, 5000, false, true).unwrap().status, SolveStatus::Unsat);

    let q_lshr = r#"
(set-logic QF_BV)
(declare-fun |x| () (_ BitVec 32))
(declare-fun |s| () (_ BitVec 32))
(assert (bvuge |s| (_ bv32 32)))
(assert (distinct (bvlshr |x| |s|) (_ bv0 32)))
(check-sat)
"#;
    assert_eq!(solve_smt2(q_lshr, 5000, false, true).unwrap().status, SolveStatus::Unsat);

    // bvashr with shift >= 32 must yield all-ones if negative, all-zeros if non-negative.
    let q_ashr = r#"
(set-logic QF_BV)
(declare-fun |x| () (_ BitVec 32))
(declare-fun |s| () (_ BitVec 32))
(define-fun t0 () Bool (bvslt |x| (_ bv0 32)))
(define-fun t1 () (_ BitVec 32) (ite t0 #xffffffff #x00000000))
(assert (bvuge |s| (_ bv32 32)))
(assert (distinct (bvashr |x| |s|) t1))
(check-sat)
"#;
    assert_eq!(solve_smt2(q_ashr, 5000, false, true).unwrap().status, SolveStatus::Unsat);

    // Counter-check: shift == 32 on x = 1 MUST give 0 (NOT 1 as wrapping shift would!).
    let q_wrap_diff = r#"
(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(assert (= x (_ bv1 32)))
(assert (= (bvshl x (_ bv32 32)) (_ bv1 32)))
(check-sat)
"#;
    assert_eq!(solve_smt2(q_wrap_diff, 5000, false, true).unwrap().status, SolveStatus::Unsat);
}

#[test]
fn smt2_exhaustive_4bit_sdiv_srem_and_shifts() {
    // Exhaustively test every (a, b) in 0..16 x 0..16 for bvsdiv, bvsrem, bvshl, bvlshr, bvashr!
    for a in 0u8..16 {
        let sa = if a >= 8 { (a as i8) - 16 } else { a as i8 };
        for b in 0u8..16 {
            let sb = if b >= 8 { (b as i8) - 16 } else { b as i8 };

            // Exact SMT-LIB2 bvsdiv(a, b) and bvsrem(a, b)
            let exp_sdiv: u8 = if b == 0 {
                if sa < 0 { 1 } else { 15 }
            } else if sa == -8 && sb == -1 {
                8 // -8 mod 16 = 8
            } else {
                ((sa / sb).rem_euclid(16)) as u8
            };
            let exp_srem: u8 = if b == 0 {
                a
            } else if sa == -8 && sb == -1 {
                0
            } else {
                ((sa % sb).rem_euclid(16)) as u8
            };
            let exp_smod: u8 = if b == 0 {
                a
            } else {
                // Exact SMT-LIB2 bvsmod: remainder with sign following divisor sb.
                let abs_a = (sa as i16).abs();
                let abs_b = (sb as i16).abs();
                let u = abs_a % abs_b;
                let res_i16 = if u == 0 {
                    0
                } else if sa >= 0 && sb >= 0 {
                    u
                } else if sa < 0 && sb >= 0 {
                    -u + (sb as i16)
                } else if sa >= 0 && sb < 0 {
                    u + (sb as i16)
                } else {
                    -u
                };
                res_i16.rem_euclid(16) as u8
            };
            let exp_shl: u8 = if b >= 4 { 0 } else { (a << b) & 15 };
            let exp_lshr: u8 = if b >= 4 { 0 } else { a >> b };
            let exp_ashr: u8 = if b >= 4 {
                if sa < 0 { 15 } else { 0 }
            } else {
                ((sa >> b).rem_euclid(16)) as u8
            };

            let smt = format!(
                "(set-logic QF_BV)
                 (declare-const a (_ BitVec 4))
                 (declare-const b (_ BitVec 4))
                 (assert (= a (_ bv{a} 4)))
                 (assert (= b (_ bv{b} 4)))
                 (assert (or
                   (distinct (bvsdiv a b) (_ bv{exp_sdiv} 4))
                   (distinct (bvsrem a b) (_ bv{exp_srem} 4))
                   (distinct (bvsmod a b) (_ bv{exp_smod} 4))
                   (distinct (bvshl a b) (_ bv{exp_shl} 4))
                   (distinct (bvlshr a b) (_ bv{exp_lshr} 4))
                   (distinct (bvashr a b) (_ bv{exp_ashr} 4))))
                 (check-sat)"
            );
            let res = solve_smt2(&smt, 5000, false, false).unwrap();
            assert_eq!(
                res.status,
                SolveStatus::Unsat,
                "4-bit SMT-LIB2 mismatch for a={a} ({sa}), b={b} ({sb})"
            );
        }
    }
}

#[test]
fn smt2_wide_128_and_256_bit_simd_and_big_constants() {
    // 128-bit XMM constant > u64::MAX (`2^128 - 1 = 340282366920938463463374607431768211455`)
    // Prove: (bvnot |xmm0|) == (bvxor |xmm0| (_ bv340282366920938463463374607431768211455 128))
    let q128 = r#"
(set-logic QF_BV)
(declare-fun |xmm0| () (_ BitVec 128))
(define-fun t0 () (_ BitVec 128) (bvnot |xmm0|))
(define-fun t1 () (_ BitVec 128) (bvxor |xmm0| (_ bv340282366920938463463374607431768211455 128)))
(define-fun t2 () Bool (distinct t0 t1))
(assert t2)
(check-sat)
"#;
    assert_eq!(solve_smt2(q128, 5000, false, true).unwrap().status, SolveStatus::Unsat);

    // 256-bit YMM lane-wise shuffle + blend + SAT model extraction!
    let q256_sat = r#"
(set-logic QF_BV)
(declare-fun |ymm0| () (_ BitVec 256))
(define-fun t0 () (_ BitVec 128) ((_ extract 255 128) |ymm0|))
(define-fun t1 () (_ BitVec 128) ((_ extract 127 0) |ymm0|))
(assert (= t0 #x0123456789abcdef0123456789abcdef))
(assert (= t1 #xfedcba9876543210fedcba9876543210))
(check-sat)
"#;
    let res = solve_smt2(q256_sat, 5000, true, true).unwrap();
    assert_eq!(res.status, SolveStatus::Sat);
    let ModelVal::BvHex(ref hex) = res.model["ymm0"] else {
        panic!("expected BvHex model for ymm0");
    };
    assert_eq!(
        hex,
        "0x0123456789abcdef0123456789abcdeffedcba9876543210fedcba9876543210"
    );
}

#[test]
fn smt2_gf2_xor_cone_collapses_512_xor_crc_miter_instantly() {
    // Build a 256-bit CRC/GF(2)-like parity miter where `old` XORs 64 shifted/masked terms
    // left-to-right and `new` XORs the exact same terms in reversed/paired SIMD tree order!
    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for i in 0..8 {
        smt.push_str(&format!("(declare-fun |v{i}| () (_ BitVec 64))\n"));
    }
    // Build 32 base terms via shifts and masks.
    let mut terms = Vec::new();
    for i in 0..32 {
        let src = format!("|v{}|", i % 8);
        let sh = (i * 3) % 48;
        let name = format!("b{i}");
        smt.push_str(&format!(
            "(define-fun {name} () (_ BitVec 64) (bvshl {src} (_ bv{sh} 64)))\n"
        ));
        terms.push(name);
    }
    // `old`: linear left-associated XOR chain (plus a redundant double-XOR cancel!).
    smt.push_str("(define-fun old0 () (_ BitVec 64) b0)\n");
    for i in 1..terms.len() {
        smt.push_str(&format!(
            "(define-fun old{i} () (_ BitVec 64) (bvxor old{} {}))\n",
            i - 1,
            terms[i]
        ));
    }
    smt.push_str("(define-fun old_final () (_ BitVec 64) (bvxor (bvxor old31 |v3|) |v3|))\n");

    // `new`: balanced binary tree in permuted order!
    let mut perm: Vec<String> = (0..32).map(|i| terms[(i * 7 + 5) % 32].clone()).collect();
    let mut round = 0;
    while perm.len() > 1 {
        let mut next = Vec::new();
        for (idx, chunk) in perm.chunks(2).enumerate() {
            let nm = format!("n_{round}_{idx}");
            smt.push_str(&format!(
                "(define-fun {nm} () (_ BitVec 64) (bvxor {} {}))\n",
                chunk[0], chunk[1]
            ));
            next.push(nm);
        }
        perm = next;
        round += 1;
    }
    smt.push_str(&format!("(assert (distinct old_final {}))\n(check-sat)\n", perm[0]));

    let res = solve_smt2(&smt, 5000, false, true).unwrap();
    assert_eq!(res.status, SolveStatus::Unsat);
    // GF(2) XOR-cone canonicalization collapses this miter in a few milliseconds!
    assert!(
        res.elapsed_us < 100_000,
        "expected GF(2) XOR collapse < 100ms, got {} us",
        res.elapsed_us
    );
}

#[test]
fn smt2_fraig_sweeps_256bit_simd_lane_miter() {
    // 256-bit YMM miter comparing two different schedules of 8x32-bit saturating-add + min + blend:
    // `old`: lane-by-lane `min(sat_add(a_i, sat_sub(b_i, a_i)), k_i)`
    // `new`: fused SIMD `min(max(a_i, b_i), k_i)` across all 8 lanes packed into 256 bits!
    // Without FRAIG, solving 8 independent 32-bit lanes together multiplies the search space;
    // with FRAIG, each lane's internal nodes prove & merge independently bottom-up!
    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    smt.push_str("(declare-fun |ymm_a| () (_ BitVec 256))\n");
    smt.push_str("(declare-fun |ymm_b| () (_ BitVec 256))\n");
    smt.push_str("(declare-fun |ymm_k| () (_ BitVec 256))\n");
    let mut old_lanes = Vec::new();
    let mut new_lanes = Vec::new();
    for lane in 0..8 {
        let lo = lane * 32;
        let hi = lo + 31;
        smt.push_str(&format!(
            "(define-fun a{lane} () (_ BitVec 32) ((_ extract {hi} {lo}) |ymm_a|))\n"
        ));
        smt.push_str(&format!(
            "(define-fun b{lane} () (_ BitVec 32) ((_ extract {hi} {lo}) |ymm_b|))\n"
        ));
        smt.push_str(&format!(
            "(define-fun k{lane} () (_ BitVec 32) ((_ extract {hi} {lo}) |ymm_k|))\n"
        ));
        // old lane: min(sat_add(a, sat_sub(b, a)), k)
        smt.push_str(&format!(
            "(define-fun ssub{lane} () (_ BitVec 32) (ite (bvult b{lane} a{lane}) (_ bv0 32) (bvsub b{lane} a{lane})))\n"
        ));
        smt.push_str(&format!(
            "(define-fun sum{lane} () (_ BitVec 32) (bvadd a{lane} ssub{lane}))\n"
        ));
        smt.push_str(&format!(
            "(define-fun sadd{lane} () (_ BitVec 32) (ite (bvult sum{lane} a{lane}) #xffffffff sum{lane}))\n"
        ));
        smt.push_str(&format!(
            "(define-fun ol{lane} () (_ BitVec 32) (ite (bvult sadd{lane} k{lane}) sadd{lane} k{lane}))\n"
        ));
        // new lane: min(max(a, b), k)
        smt.push_str(&format!(
            "(define-fun mx{lane} () (_ BitVec 32) (ite (bvugt a{lane} b{lane}) a{lane} b{lane}))\n"
        ));
        smt.push_str(&format!(
            "(define-fun nl{lane} () (_ BitVec 32) (ite (bvult mx{lane} k{lane}) mx{lane} k{lane}))\n"
        ));
        old_lanes.push(format!("ol{lane}"));
        new_lanes.push(format!("nl{lane}"));
    }
    old_lanes.reverse();
    new_lanes.reverse();
    smt.push_str(&format!(
        "(define-fun old_ymm () (_ BitVec 256) (concat {}))\n",
        old_lanes.join(" ")
    ));
    smt.push_str(&format!(
        "(define-fun new_ymm () (_ BitVec 256) (concat {}))\n",
        new_lanes.join(" ")
    ));
    smt.push_str("(assert (distinct old_ymm new_ymm))\n(check-sat)\n");

    let res = solve_smt2(&smt, 5000, false, true).unwrap();
    assert_eq!(res.status, SolveStatus::Unsat);
    assert!(
        res.fraig_merges > 0,
        "expected FRAIG to discover and merge equivalent lane nodes, got 0 merges"
    );
}

#[test]
fn smt2_handles_let_bindings_and_gracefully_rejects_arrays() {
    let q_let = r#"
(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(assert (let ((a (bvadd x (_ bv1 64))) (b (bvsub x (_ bv1 64))))
          (distinct (bvsub a b) (_ bv2 64))))
(check-sat)
"#;
    assert_eq!(solve_smt2(q_let, 5000, false, true).unwrap().status, SolveStatus::Unsat);

    // Bounded flat BV array read is now supported directly!
    let q_arr = r#"
(set-logic QF_ABV)
(declare-fun |mem| () (Array (_ BitVec 64) (_ BitVec 8)))
(assert (= (select |mem| (_ bv0 64)) (_ bv1 8)))
(check-sat)
"#;
    let res = solve_smt2(q_arr, 5000, false, true).unwrap();
    assert_eq!(res.status, SolveStatus::Sat);

    // Array extensionality `(= mem1 mem2)` and nested arrays must fail closed with Unknown!
    let q_ext = r#"
(set-logic QF_ABV)
(declare-fun |m1| () (Array (_ BitVec 64) (_ BitVec 8)))
(declare-fun |m2| () (Array (_ BitVec 64) (_ BitVec 8)))
(assert (= |m1| |m2|))
(check-sat)
"#;
    let res_ext = solve_smt2(q_ext, 5000, false, true).unwrap();
    assert_eq!(res_ext.status, SolveStatus::Unknown);
    assert!(res_ext.reason.as_deref().unwrap_or("").contains("extensionality"));

    let q_nested = r#"
(set-logic QF_ABV)
(declare-const m (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 8))))
(check-sat)
"#;
    let res_nested = solve_smt2(q_nested, 5000, false, true).unwrap();
    assert_eq!(res_nested.status, SolveStatus::Unknown);
}

#[test]
fn smt2_respects_wall_clock_timeout() {
    // Hard 64-bit non-linear semiprime factoring query that won't finish in 120ms -> must return Unknown promptly!
    let hard = r#"
(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(assert (bvugt a (_ bv1 64)))
(assert (bvugt b (_ bv1 64)))
(assert (= (bvmul ((_ zero_extend 64) a) ((_ zero_extend 64) b)) #x0000000000000000fffffffb0000000d))
(check-sat)
"#;
    let t0 = std::time::Instant::now();
    let res = solve_smt2(hard, 120, false, true).unwrap();
    let elapsed_ms = t0.elapsed().as_millis();
    assert_eq!(res.status, SolveStatus::Unknown);
    assert!(
        elapsed_ms < 1500,
        "timeout_ms=120 took too long: {elapsed_ms} ms"
    );
}

#[test]
fn x86_baugh_wooley_exhaustive_4bit_signed_and_mixed() {
    // Exhaustively test every (a, b) in 0..16 x 0..16 for:
    //  1) sign_extend(4->8, a) * sign_extend(4->8, b)  [PMADDWD style: iN * iN -> i2N]
    //  2) zero_extend(4->8, a) * sign_extend(4->8, b)  [PMADDUBSW style: uN * iN -> i2N]
    //  3) sign_extend(4->8, a) * zero_extend(4->8, b)  [symmetric mixed]
    //  4) sign_extend(1->8, s) * sign_extend(4->8, b)  [ka == 1 edge case!]
    for a in 0u8..16 {
        let sa = if a >= 8 { (a as i16) - 16 } else { a as i16 };
        let ua = a as i16;
        let s1 = if (a & 1) != 0 { -1i16 } else { 0i16 };
        for b in 0u8..16 {
            let sb = if b >= 8 { (b as i16) - 16 } else { b as i16 };
            let ub = b as i16;

            let exp_ss = (sa * sb).rem_euclid(256) as u8;
            let exp_us = (ua * sb).rem_euclid(256) as u8;
            let exp_su = (sa * ub).rem_euclid(256) as u8;
            let exp_1s = (s1 * sb).rem_euclid(256) as u8;

            let smt = format!(
                "(set-logic QF_BV)
                 (declare-const a (_ BitVec 4))
                 (declare-const b (_ BitVec 4))
                 (assert (= a (_ bv{a} 4)))
                 (assert (= b (_ bv{b} 4)))
                 (define-fun sa () (_ BitVec 8) ((_ sign_extend 4) a))
                 (define-fun ua () (_ BitVec 8) ((_ zero_extend 4) a))
                 (define-fun sb () (_ BitVec 8) ((_ sign_extend 4) b))
                 (define-fun ub () (_ BitVec 8) ((_ zero_extend 4) b))
                 (define-fun s1 () (_ BitVec 8) ((_ sign_extend 7) ((_ extract 0 0) a)))
                 (assert (or
                   (distinct (bvmul sa sb) (_ bv{exp_ss} 8))
                   (distinct (bvmul ua sb) (_ bv{exp_us} 8))
                   (distinct (bvmul sa ub) (_ bv{exp_su} 8))
                   (distinct (bvmul s1 sb) (_ bv{exp_1s} 8))))
                 (check-sat)"
            );
            let res = solve_smt2(&smt, 5000, false, false).unwrap();
            assert_eq!(
                res.status,
                SolveStatus::Unsat,
                "Baugh-Wooley mismatch for a={a} (sa={sa}), b={b} (sb={sb})"
            );
        }
    }

    // Also prove full symbolic equivalence against raw two's-complement bit-blasting at 4->8 bits:
    // `(sext(a) + sext(c)) * sext(b) == sext(a)*sext(b) + sext(c)*sext(b)` (symbolic inputs!)
    let sym_smt = r#"
(set-logic QF_BV)
(declare-const a (_ BitVec 4))
(declare-const b (_ BitVec 4))
(declare-const c (_ BitVec 4))
(define-fun sa () (_ BitVec 8) ((_ sign_extend 4) a))
(define-fun sb () (_ BitVec 8) ((_ sign_extend 4) b))
(define-fun sc () (_ BitVec 8) ((_ sign_extend 4) c))
(define-fun ub () (_ BitVec 8) ((_ zero_extend 4) b))
(assert (or
  (distinct (bvmul (bvadd sa sc) sb) (bvadd (bvmul sa sb) (bvmul sc sb)))
  (distinct (bvmul (bvadd sa sc) ub) (bvadd (bvmul sa ub) (bvmul sc ub)))))
(check-sat)
"#;
    assert_eq!(
        solve_smt2(sym_smt, 5000, false, true).unwrap().status,
        SolveStatus::Unsat
    );
}

#[test]
fn x86_pmaddwd_128bit_coi_and_baugh_wooley() {
    // 128-bit x86 PMADDWD equivalence across 4 independent 32-bit lanes (each lane adds
    // two i16*i16 -> i32 sign-extended products). Tests Baugh-Wooley + COI parallel lanes!
    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    smt.push_str("(declare-fun |xmm_a| () (_ BitVec 128))\n");
    smt.push_str("(declare-fun |xmm_b| () (_ BitVec 128))\n");
    let mut old_lanes = Vec::new();
    let mut new_lanes = Vec::new();
    for lane in 0..4 {
        let e0_lo = lane * 32;
        let e0_hi = e0_lo + 15;
        let e1_lo = e0_lo + 16;
        let e1_hi = e0_lo + 31;
        smt.push_str(&format!(
            "(define-fun a{lane}_0 () (_ BitVec 32) ((_ sign_extend 16) ((_ extract {e0_hi} {e0_lo}) |xmm_a|)))\n\
             (define-fun a{lane}_1 () (_ BitVec 32) ((_ sign_extend 16) ((_ extract {e1_hi} {e1_lo}) |xmm_a|)))\n\
             (define-fun b{lane}_0 () (_ BitVec 32) ((_ sign_extend 16) ((_ extract {e0_hi} {e0_lo}) |xmm_b|)))\n\
             (define-fun b{lane}_1 () (_ BitVec 32) ((_ sign_extend 16) ((_ extract {e1_hi} {e1_lo}) |xmm_b|)))\n\
             (define-fun old_{lane} () (_ BitVec 32) (bvadd (bvmul a{lane}_0 b{lane}_0) (bvmul a{lane}_1 b{lane}_1)))\n\
             (define-fun new_{lane} () (_ BitVec 32) (bvadd (bvmul b{lane}_1 a{lane}_1) (bvmul b{lane}_0 a{lane}_0)))\n"
        ));
        old_lanes.push(format!("old_{lane}"));
        new_lanes.push(format!("new_{lane}"));
    }
    old_lanes.reverse();
    new_lanes.reverse();
    smt.push_str(&format!(
        "(define-fun old_xmm () (_ BitVec 128) (concat {}))\n\
         (define-fun new_xmm () (_ BitVec 128) (concat {}))\n\
         (assert (distinct old_xmm new_xmm))\n(check-sat)\n",
        old_lanes.join(" "),
        new_lanes.join(" ")
    ));
    let res = solve_smt2(&smt, 5000, false, true).unwrap();
    assert_eq!(res.status, SolveStatus::Unsat);
}

#[test]
fn x86_pshufb_4level_mux_cofactor_and_coi() {
    // Models x86 PSHUFB 16-byte ASCII hex LUT (4-level nested ITE mux tree per byte)
    // vs scalar branchy hex conversion `if n < 10 { n + '0' } else { n + 'a' - 10 }`!
    let hex_bytes: [u8; 16] = *b"0123456789abcdef";
    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    smt.push_str("(declare-fun |xmm_in| () (_ BitVec 128))\n");
    let mut old_bytes = Vec::new();
    let mut new_bytes = Vec::new();
    for i in 0..16 {
        let lo = i * 8;
        let hi = lo + 7;
        // Low nibble (0..15) per byte
        smt.push_str(&format!(
            "(define-fun nib{i} () (_ BitVec 8) (bvand ((_ extract {hi} {lo}) |xmm_in|) #x0f))\n"
        ));
        // Scalar branchy hex
        smt.push_str(&format!(
            "(define-fun old_b{i} () (_ BitVec 8) (ite (bvult nib{i} #x0a) (bvadd nib{i} #x30) (bvadd nib{i} #x57)))\n"
        ));
        // PSHUFB 4-level mux tree selecting on bits 0..3 of nib{i}
        let mut level: Vec<String> = (0..16)
            .map(|k| format!("(_ bv{} 8)", hex_bytes[k]))
            .collect();
        for bit in 0..4 {
            let mut next = Vec::new();
            smt.push_str(&format!(
                "(define-fun sel{i}_{bit} () Bool (= ((_ extract {bit} {bit}) nib{i}) #b1))\n"
            ));
            for pair in 0..level.len() / 2 {
                let nm = format!("mux{i}_{bit}_{pair}");
                smt.push_str(&format!(
                    "(define-fun {nm} () (_ BitVec 8) (ite sel{i}_{bit} {} {}))\n",
                    level[pair * 2 + 1],
                    level[pair * 2]
                ));
                next.push(nm);
            }
            level = next;
        }
        old_bytes.push(format!("old_b{i}"));
        new_bytes.push(level[0].clone());
    }
    old_bytes.reverse();
    new_bytes.reverse();
    smt.push_str(&format!(
        "(define-fun old_xmm () (_ BitVec 128) (concat {}))\n\
         (define-fun new_xmm () (_ BitVec 128) (concat {}))\n\
         (assert (distinct old_xmm new_xmm))\n(check-sat)\n",
        old_bytes.join(" "),
        new_bytes.join(" ")
    ));
    let res = solve_smt2(&smt, 5000, false, true).unwrap();
    assert_eq!(res.status, SolveStatus::Unsat);
    assert!(
        res.elapsed_us < 100_000,
        "expected PSHUFB 16-byte mux LUT miter < 100ms, got {} us",
        res.elapsed_us
    );
}

#[test]
fn x86_pclmul_gf2_512_leaf_xor_cone() {
    // Chained GF(2) carry-less fold with 180 distinct XOR leaves (> old 128 limit, <= new 512 limit!)
    // comparing left-associated chain vs reversed/shuffled balanced tree.
    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for i in 0..6 {
        smt.push_str(&format!("(declare-fun |w{i}| () (_ BitVec 64))\n"));
    }
    let mut terms = Vec::new();
    // 180 shifted terms over 6 64-bit registers
    for i in 0..180 {
        let reg = i % 6;
        let sh = (i / 6) % 32;
        let nm = format!("t{i}");
        smt.push_str(&format!(
            "(define-fun {nm} () (_ BitVec 64) (bvand (bvshl |w{reg}| (_ bv{sh} 64)) (bvlshr |w{}| (_ bv{} 64))))\n",
            (reg + 1) % 6,
            (sh + 3) % 32
        ));
        terms.push(nm);
    }
    smt.push_str("(define-fun o0 () (_ BitVec 64) t0)\n");
    for i in 1..terms.len() {
        smt.push_str(&format!(
            "(define-fun o{i} () (_ BitVec 64) (bvxor o{} {}))\n",
            i - 1,
            terms[i]
        ));
    }
    // Permuted balanced tree (gcd(17, 180) = 1 -> bijection!)
    let mut cur: Vec<String> = (0..180).map(|i| terms[(i * 17 + 11) % 180].clone()).collect();
    let mut r = 0;
    while cur.len() > 1 {
        let mut nxt = Vec::new();
        for (idx, ch) in cur.chunks(2).enumerate() {
            if ch.len() == 1 {
                nxt.push(ch[0].clone());
            } else {
                let nm = format!("n{r}_{idx}");
                smt.push_str(&format!(
                    "(define-fun {nm} () (_ BitVec 64) (bvxor {} {}))\n",
                    ch[0], ch[1]
                ));
                nxt.push(nm);
            }
        }
        cur = nxt;
        r += 1;
    }
    smt.push_str(&format!(
        "(assert (distinct o{} {}))\n(check-sat)\n",
        terms.len() - 1,
        cur[0]
    ));
    let res = solve_smt2(&smt, 5000, false, true).unwrap();
    assert_eq!(res.status, SolveStatus::Unsat);
    assert!(
        res.elapsed_us < 150_000,
        "expected 180-leaf GF(2) cone collapse < 150ms, got {} us",
        res.elapsed_us
    );
}

#[test]
fn x86_fast_sim_sat_and_coi_precondition_sat_model() {
    // 1. Mutated 256-bit SIMD miter with lane 5 buggy -> instant SAT via 256-pattern x86-edge sim!
    let mut smt_bug = String::new();
    smt_bug.push_str("(set-logic QF_BV)\n(declare-fun |ymm_a| () (_ BitVec 256))\n");
    let mut old_l = Vec::new();
    let mut new_l = Vec::new();
    for lane in 0..8 {
        let lo = lane * 32;
        let hi = lo + 31;
        smt_bug.push_str(&format!(
            "(define-fun x{lane} () (_ BitVec 32) ((_ extract {hi} {lo}) |ymm_a|))\n"
        ));
        if lane == 5 {
            smt_bug.push_str(&format!(
                "(define-fun o{lane} () (_ BitVec 32) (bvadd x{lane} (_ bv1 32)))\n\
                 (define-fun n{lane} () (_ BitVec 32) (bvadd x{lane} (_ bv2 32)))\n"
            ));
        } else {
            smt_bug.push_str(&format!(
                "(define-fun o{lane} () (_ BitVec 32) (bvadd x{lane} (_ bv1 32)))\n\
                 (define-fun n{lane} () (_ BitVec 32) (bvadd (_ bv1 32) x{lane}))\n"
            ));
        }
        old_l.push(format!("o{lane}"));
        new_l.push(format!("n{lane}"));
    }
    old_l.reverse();
    new_l.reverse();
    smt_bug.push_str(&format!(
        "(assert (distinct (concat {}) (concat {})))\n(check-sat)\n",
        old_l.join(" "),
        new_l.join(" ")
    ));
    let res_fast = solve_smt2(&smt_bug, 5000, true, true).unwrap();
    assert_eq!(res_fast.status, SolveStatus::Sat);
    assert!(res_fast.model.contains_key("ymm_a"));
    assert!(
        res_fast.elapsed_us < 20_000,
        "expected fast-SAT sim < 20ms, got {} us",
        res_fast.elapsed_us
    );

    // 2. Deep SAT with strict precondition across 4 independent 32-bit lanes:
    //    Only differs in lane 2 when lane 2 == 0x1337beef (impossible to hit by 256 random patterns!),
    //    AND requires precondition `lane 0 == 0xcafebabe`! Verifies COI preserves preconditions + exact model!
    let smt_pre = r#"
(set-logic QF_BV)
(declare-fun |xmm_a| () (_ BitVec 128))
(define-fun l0 () (_ BitVec 32) ((_ extract 31 0) |xmm_a|))
(define-fun l1 () (_ BitVec 32) ((_ extract 63 32) |xmm_a|))
(define-fun l2 () (_ BitVec 32) ((_ extract 95 64) |xmm_a|))
(define-fun l3 () (_ BitVec 32) ((_ extract 127 96) |xmm_a|))
(assert (= l0 #xcafebabe))
(define-fun o0 () (_ BitVec 32) (bvadd l0 (_ bv1 32)))
(define-fun n0 () (_ BitVec 32) (bvadd (_ bv1 32) l0))
(define-fun o1 () (_ BitVec 32) (bvxor l1 #x12345678))
(define-fun n1 () (_ BitVec 32) (bvxor #x12345678 l1))
(define-fun o2 () (_ BitVec 32) l2)
(define-fun n2 () (_ BitVec 32) (ite (= l2 #x1337beef) #x00000000 l2))
(define-fun o3 () (_ BitVec 32) (bvand l3 #xff00ff00))
(define-fun n3 () (_ BitVec 32) (bvand #xff00ff00 l3))
(assert (distinct (concat o3 o2 o1 o0) (concat n3 n2 n1 n0)))
(check-sat)
"#;
    let res_pre = solve_smt2(smt_pre, 5000, true, true).unwrap();
    assert_eq!(res_pre.status, SolveStatus::Sat);
    let ModelVal::BvHex(ref hex) = res_pre.model["xmm_a"] else {
        panic!("expected BvHex model for xmm_a");
    };
    assert_eq!(hex.len(), 2 + 32, "expected 128-bit hex string, got {hex}");
    // Low 32 bits (last 8 hex chars) MUST satisfy precondition `l0 == 0xcafebabe`,
    // and lane 2 (chars 10..18) MUST satisfy `l2 == 0x1337beef`!
    assert_eq!(&hex[26..34], "cafebabe", "precondition violated in model: {hex}");
    assert_eq!(&hex[10..18], "1337beef", "lane-2 witness wrong in model: {hex}");
}

#[test]
fn smt2_lazy_qf_aufbv_logic_accepts_pure_bv_and_rejects_real_uf_or_array() {
    // Layer-1 Pare queries declare `(set-logic QF_AUFBV)` even when zero Arrays / UFs exist!
    for logic in ["QF_AUFBV", "QF_ABV", "QF_UFBV", "AUFBV"] {
        let q = format!(
            "(set-logic {logic})
             (declare-fun |a| () (_ BitVec 64))
             (declare-fun |b| () (_ BitVec 64))
             (define-fun t0 () (_ BitVec 64) (bvxor |a| |b|))
             (define-fun t1 () (_ BitVec 64) (bvxor t0 |a|))
             (assert (distinct t1 |b|))
             (check-sat)"
        );
        let res = solve_smt2(&q, 5000, false, true).unwrap();
        assert_eq!(res.status, SolveStatus::Unsat, "failed on lazy logic {logic}");
    }

    // Bounded BV uninterpreted function is now supported directly via lazy CEGAR Ackermannization!
    let q_uf = r#"
(set-logic QF_AUFBV)
(declare-fun |f| ((_ BitVec 64)) (_ BitVec 64))
(declare-fun |x| () (_ BitVec 64))
(assert (distinct (|f| |x|) |x|))
(check-sat)
"#;
    let res_uf = solve_smt2(q_uf, 5000, false, true).unwrap();
    assert_eq!(res_uf.status, SolveStatus::Sat);

    // Non-BV UF sort (Int) and >64 Ackermann sites must still fail closed cleanly with Unknown!
    let q_int_uf = r#"
(set-logic QF_AUFLIA)
(declare-fun f (Int) Int)
(declare-const x Int)
(assert (= (f x) x))
(check-sat)
"#;
    let res_int = solve_smt2(q_int_uf, 5000, false, true).unwrap();
    assert_eq!(res_int.status, SolveStatus::Unknown);

    let mut q_overcap = String::from("(set-logic QF_UFBV)\n(declare-fun f ((_ BitVec 8)) (_ BitVec 8))\n");
    for i in 0..70u8 {
        q_overcap.push_str(&format!("(assert (= (f (_ bv{i} 8)) (_ bv{i} 8)))\n"));
    }
    q_overcap.push_str("(check-sat)\n");
    let res_cap = solve_smt2(&q_overcap, 5000, false, true).unwrap();
    assert_eq!(res_cap.status, SolveStatus::Unknown);
    assert!(res_cap.reason.as_deref().unwrap_or("").contains("cap"));
}

#[test]
fn smt2_dead_flag_ast_slicing_prunes_before_bitblasting() {
    // 50 heavy dead 64x64 multipliers (simulating dead x86 flags / upper lanes) + 1 tiny live goal!
    let mut smt = String::new();
    smt.push_str("(set-logic QF_AUFBV)\n");
    smt.push_str("(declare-fun |rax| () (_ BitVec 64))\n");
    smt.push_str("(declare-fun |rbx| () (_ BitVec 64))\n");
    for i in 0..50 {
        smt.push_str(&format!(
            "(define-fun dead_flag_{i} () (_ BitVec 64) (bvmul (bvadd |rax| (_ bv{i} 64)) (bvadd |rbx| (_ bv{} 64))))\n",
            i + 1
        ));
    }
    smt.push_str("(define-fun live_old () (_ BitVec 64) (bvadd |rax| |rbx|))\n");
    smt.push_str("(define-fun live_new () (_ BitVec 64) (bvadd |rbx| |rax|))\n");
    smt.push_str("(assert (distinct live_old live_new))\n(check-sat)\n");

    let res = solve_smt2(&smt, 5000, false, true).unwrap();
    assert_eq!(res.status, SolveStatus::Unsat);
    assert_eq!(res.dead_defs_sliced, 50);
    assert!(
        res.aig_nodes < 1000,
        "dead 64-bit multipliers should not have been bit-blasted! got {} AIG nodes",
        res.aig_nodes
    );
}

#[test]
fn smt2_untrusted_cut_lemmas_emitted_bottom_up_and_sound() {
    // 256-bit 2-stage SIMD miter:
    //   Stage 1: r{i} = min(a{i}, b{i}) + sat_sub(a{i}, b{i})  == a{i}
    //   Stage 2: o{i} = (r{i} & ~m{i}) | (b{i} & m{i})         == n{i} = a{i} ^ (m{i} & (a{i} ^ b{i}))
    let mut defs = String::new();
    defs.push_str("(set-logic QF_BV)\n");
    defs.push_str("(declare-fun |a| () (_ BitVec 256))\n");
    defs.push_str("(declare-fun |b| () (_ BitVec 256))\n");
    defs.push_str("(declare-fun |m| () (_ BitVec 256))\n");
    let mut ol = Vec::new();
    let mut nl = Vec::new();
    for i in 0..8 {
        let lo = i * 32;
        let hi = lo + 31;
        defs.push_str(&format!(
            "(define-fun a{i} () (_ BitVec 32) ((_ extract {hi} {lo}) |a|))\n\
             (define-fun b{i} () (_ BitVec 32) ((_ extract {hi} {lo}) |b|))\n\
             (define-fun m{i} () (_ BitVec 32) ((_ extract {hi} {lo}) |m|))\n\
             (define-fun mn{i} () (_ BitVec 32) (ite (bvult a{i} b{i}) a{i} b{i}))\n\
             (define-fun ss{i} () (_ BitVec 32) (ite (bvult a{i} b{i}) (_ bv0 32) (bvsub a{i} b{i})))\n\
             (define-fun r{i} () (_ BitVec 32) (bvadd mn{i} ss{i}))\n\
             (define-fun o{i} () (_ BitVec 32) (bvor (bvand r{i} (bvnot m{i})) (bvand b{i} m{i})))\n\
             (define-fun n{i} () (_ BitVec 32) (bvxor a{i} (bvand m{i} (bvxor a{i} b{i}))))\n"
        ));
        ol.push(format!("o{i}"));
        nl.push(format!("n{i}"));
    }
    ol.reverse();
    nl.reverse();
    defs.push_str(&format!(
        "(define-fun old_m () (_ BitVec 256) (concat {}))\n\
         (define-fun new_m () (_ BitVec 256) (concat {}))\n",
        ol.join(" "),
        nl.join(" ")
    ));
    let full_smt = format!("{defs}(assert (distinct old_m new_m))\n(check-sat)\n");

    let res = solve_smt2_with_cuts(&full_smt, 5000, false, true, true).unwrap();
    assert_eq!(res.status, SolveStatus::Unsat);
    // Must discover stage-1 & stage-2 lane cuts (`a{i} == r{i}`, `o{i} == n{i}`) while
    // excluding the monolithic top-level `(old_m, new_m)` pair!
    assert!(
        res.cuts.len() >= 16,
        "expected >= 16 lane cuts, got {:?}",
        res.cuts
    );
    assert!(
        res.cuts
            .iter()
            .all(|c| !((c.lhs == "old_m" && c.rhs == "new_m") || (c.lhs == "new_m" && c.rhs == "old_m"))),
        "top-level goal must not be emitted as a redundant self-cut"
    );

    // Inductively replay EVERY emitted cut + final miter: every step must be independently UNSAT!
    let mut assumed = String::new();
    for cut in &res.cuts {
        let step_q = format!(
            "{defs}{assumed}(assert (distinct {} {}))\n(check-sat)\n",
            cut.lhs, cut.rhs
        );
        let step_res = solve_smt2(&step_q, 5000, false, true).unwrap();
        assert_eq!(
            step_res.status,
            SolveStatus::Unsat,
            "cut lemma ({} == {}) failed inductive check!",
            cut.lhs,
            cut.rhs
        );
        assumed.push_str(&format!("(assert (= {} {}))\n", cut.lhs, cut.rhs));
    }
    let final_q = format!("{defs}{assumed}(assert (distinct old_m new_m))\n(check-sat)\n");
    assert_eq!(
        solve_smt2(&final_q, 5000, false, true).unwrap().status,
        SolveStatus::Unsat
    );

    // Also verify zero-spawn single-threaded COI (`max_threads = 1`) for outer multi-worker pools!
    let seq_res =
        pare_bv_sat::smt2_parser::solve_smt2_full(&full_smt, 5000, false, true, true, 1).unwrap();
    assert_eq!(seq_res.status, SolveStatus::Unsat);
    assert_eq!(seq_res.cuts.len(), res.cuts.len());
    // Also verify the pruned symbol-substituted cut_plan!
    assert!(
        !res.cut_plan.is_empty(),
        "expected non-empty cut_plan for 2-stage 256-bit SIMD miter"
    );
    for (idx, sub_smt) in res.cut_plan.iter().enumerate() {
        let sub_res = solve_smt2(sub_smt, 5000, false, true).unwrap();
        assert_eq!(
            sub_res.status,
            SolveStatus::Unsat,
            "cut_plan step {idx} failed:\n{sub_smt}"
        );
    }
}

#[test]
fn smt2_incremental_session_push_pop_and_walker_batch() {
    use pare_bv_sat::smt2_parser::Smt2Session;

    let base = r#"
(set-logic QF_AUFBV)
(declare-fun |x| () (_ BitVec 32))
(declare-fun |y| () (_ BitVec 32))
(define-fun s () (_ BitVec 32) (bvadd |x| |y|))
(assert (bvule |x| (_ bv100 32)))
(assert (bvule |y| (_ bv100 32)))
"#;
    let mut sess = Smt2Session::new();
    sess.exec_smt2(base, 5000, false).unwrap();
    assert_eq!(sess.depth(), 0);

    // Push frame 1: impossible sum > 200 -> UNSAT
    let r1 = sess
        .exec_smt2("(push 1)(assert (bvugt s (_ bv200 32)))(check-sat)(pop 1)", 5000, false)
        .unwrap();
    assert_eq!(r1.len(), 1);
    assert_eq!(r1[0].status, SolveStatus::Unsat);
    assert_eq!(sess.depth(), 0);

    // Push frame 2: feasible sum == 150 -> SAT with valid model x + y == 150, x <= 100, y <= 100!
    let r2 = sess
        .exec_smt2("(push 1)(assert (= s (_ bv150 32)))(check-sat)(pop 1)", 5000, true)
        .unwrap();
    assert_eq!(r2.len(), 1);
    assert_eq!(r2[0].status, SolveStatus::Sat);
    let ModelVal::BvHex(ref hx) = r2[0].model["x"] else { panic!("missing x") };
    let ModelVal::BvHex(ref hy) = r2[0].model["y"] else { panic!("missing y") };
    let vx = u32::from_str_radix(&hx[2..], 16).unwrap();
    let vy = u32::from_str_radix(&hy[2..], 16).unwrap();
    assert!(vx <= 100 && vy <= 100 && vx.wrapping_add(vy) == 150);

    // Walker-compact-style batch: 256 small queries on the same shared base DAG!
    let queries: Vec<String> = (0u32..256)
        .map(|k| format!("(= s (_ bv{k} 32))"))
        .collect();
    let batch = sess.check_batch(&queries, 5000, false).unwrap();
    assert_eq!(batch.len(), 256);
    for (k, r) in batch.iter().enumerate() {
        let expected = if k <= 200 {
            SolveStatus::Sat
        } else {
            SolveStatus::Unsat
        };
        assert_eq!(r.status, expected, "batch query k={k} mismatch");
    }

    // Also verify push/pop inside a single `solve_smt2` script!
    let inline_pp = r#"
(set-logic QF_BV)
(declare-const a (_ BitVec 16))
(push 1)
(assert (= a (_ bv5 16)))
(assert (= a (_ bv6 16)))
(check-sat)
(pop 1)
(push 1)
(assert (= a (_ bv7 16)))
(check-sat)
(pop 1)
"#;
    let res_pp = solve_smt2(inline_pp, 5000, true, true).unwrap();
    assert_eq!(res_pp.status, SolveStatus::Sat);
    let ModelVal::BvHex(ref ha) = res_pp.model["a"] else { panic!("missing a") };
    assert_eq!(u16::from_str_radix(&ha[2..], 16).unwrap(), 7);
}

#[test]
fn smt2_ring_poly_and_multilimb_mulx_adcx_adox_128bit() {
    // 1. 64-bit nonlinear distributive polynomial identity (`L2_bvmul` style):
    //    `(a + b) * (c + d) == a*c + a*d + b*c + b*d` (mod 2^64) -> instant UNSAT via RingPoly!
    let q_poly = r#"
(set-logic QF_BV)
(declare-fun |a| () (_ BitVec 64))
(declare-fun |b| () (_ BitVec 64))
(declare-fun |c| () (_ BitVec 64))
(declare-fun |d| () (_ BitVec 64))
(define-fun lhs () (_ BitVec 64) (bvmul (bvadd |a| |b|) (bvadd |c| |d|)))
(define-fun rhs () (_ BitVec 64)
  (bvadd (bvmul |a| |c|) (bvadd (bvmul |a| |d|) (bvadd (bvmul |b| |c|) (bvmul |b| |d|)))))
(assert (distinct lhs rhs))
(check-sat)
"#;
    let r_poly = solve_smt2(q_poly, 5000, false, true).unwrap();
    assert_eq!(r_poly.status, SolveStatus::Unsat);
    assert!(
        r_poly.elapsed_us < 100_000,
        "expected 64-bit polynomial collapse < 100ms, got {} us",
        r_poly.elapsed_us
    );

    // 2. 128-bit x86 MULX + ADCX + ADOX 2-limb multiplication equivalence:
    //    `old` = schoolbook 64-bit limbs `concat(P0[127:64] + a0*b1 + a1*b0, P0[63:0])`
    //    `new` = full 128-bit product `concat(a1, a0) * concat(b1, b0)`
    //    Both collapse to the IDENTICAL 128-bit RingPoly via carry-chain recombination!
    let q_mulx = r#"
(set-logic QF_BV)
(declare-fun |a0| () (_ BitVec 64))
(declare-fun |a1| () (_ BitVec 64))
(declare-fun |b0| () (_ BitVec 64))
(declare-fun |b1| () (_ BitVec 64))
(define-fun p0 () (_ BitVec 128) (bvmul ((_ zero_extend 64) |a0|) ((_ zero_extend 64) |b0|)))
(define-fun p0_lo () (_ BitVec 64) ((_ extract 63 0) p0))
(define-fun p0_hi () (_ BitVec 64) ((_ extract 127 64) p0))
(define-fun hi_limb () (_ BitVec 64) (bvadd p0_hi (bvadd (bvmul |a0| |b1|) (bvmul |a1| |b0|))))
(define-fun old_128 () (_ BitVec 128) (concat hi_limb p0_lo))
(define-fun new_128 () (_ BitVec 128) (bvmul (concat |a1| |a0|) (concat |b1| |b0|)))
(assert (distinct old_128 new_128))
(check-sat)
"#;
    let r_mulx = solve_smt2(q_mulx, 5000, false, true).unwrap();
    assert_eq!(r_mulx.status, SolveStatus::Unsat);
    assert!(
        r_mulx.elapsed_us < 200_000,
        "expected 128-bit MULX/ADCX carry-chain collapse < 200ms, got {} us",
        r_mulx.elapsed_us
    );

    // 3. 128-bit 2-limb ADCX addition with carry-bit `S = zext1(a0) + zext1(b0)`:
    //    `concat(a1 + b1 + zext63(S[64:64]), S[63:0]) == concat(a1, a0) + concat(b1, b0)`
    //    PLUS adversarial mutant (dropping the carry!) MUST return SAT!
    let q_adcx = r#"
(set-logic QF_BV)
(declare-fun |a0| () (_ BitVec 64))
(declare-fun |a1| () (_ BitVec 64))
(declare-fun |b0| () (_ BitVec 64))
(declare-fun |b1| () (_ BitVec 64))
(define-fun s65 () (_ BitVec 65) (bvadd ((_ zero_extend 1) |a0|) ((_ zero_extend 1) |b0|)))
(define-fun lo () (_ BitVec 64) ((_ extract 63 0) s65))
(define-fun cf () (_ BitVec 64) ((_ zero_extend 63) ((_ extract 64 64) s65)))
(define-fun hi () (_ BitVec 64) (bvadd (bvadd |a1| |b1|) cf))
(assert (distinct (concat hi lo) (bvadd (concat |a1| |a0|) (concat |b1| |b0|))))
(check-sat)
"#;
    assert_eq!(
        solve_smt2(q_adcx, 5000, false, true).unwrap().status,
        SolveStatus::Unsat
    );

    // Mutant: drop `cf` -> MUST be SAT!
    let q_adcx_bug = q_adcx.replace("(bvadd (bvadd |a1| |b1|) cf)", "(bvadd |a1| |b1|)");
    assert_eq!(
        solve_smt2(&q_adcx_bug, 5000, false, true).unwrap().status,
        SolveStatus::Sat
    );
}

#[test]
fn smt2_family5_pointer_bounds_no_wrap_and_sat_model_sound() {
    // 1. Classic x86-64 page-safety / pointer no-wrap guard:
    //    `base <= 0x00007ffffffff000 /\ len <= 0x1000` => `base + len` CANNOT wrap (`bvult(base+len, base)` is UNSAT!)
    let q_nowrap = r#"
(set-logic QF_BV)
(declare-fun |base| () (_ BitVec 64))
(declare-fun |len| () (_ BitVec 64))
(assert (bvule |base| #x00007ffffffff000))
(assert (bvule |len|  #x0000000000001000))
(assert (bvult (bvadd |base| |len|) |base|))
(check-sat)
"#;
    let r_nw = solve_smt2(q_nowrap, 5000, false, true).unwrap();
    assert_eq!(r_nw.status, SolveStatus::Unsat);
    assert!(
        r_nw.elapsed_us < 20_000,
        "expected Family-5 no-wrap guard < 20ms, got {} us",
        r_nw.elapsed_us
    );

    // 2. Contradictory bounds -> instant UNSAT!
    let q_contra = r#"
(set-logic QF_BV)
(declare-const p (_ BitVec 64))
(assert (bvuge p (_ bv1000 64)))
(assert (bvult p (_ bv500 64)))
(check-sat)
"#;
    assert_eq!(
        solve_smt2(q_contra, 5000, false, true).unwrap().status,
        SolveStatus::Unsat
    );

    // 3. CRITICAL SAT MODEL CHECK: ensure `bypass_interval_cmp` keeps bound preconditions
    //    100% enforced on SAT queries so the returned model NEVER violates `base <= 0x100`!
    let q_sat = r#"
(set-logic QF_BV)
(declare-fun |base| () (_ BitVec 64))
(declare-fun |len| () (_ BitVec 64))
(assert (bvule |base| (_ bv256 64)))
(assert (bvule |len| (_ bv16 64)))
(assert (= (bvadd |base| |len|) (_ bv261 64)))
(check-sat)
"#;
    let r_sat = solve_smt2(q_sat, 5000, true, true).unwrap();
    assert_eq!(r_sat.status, SolveStatus::Sat);
    let ModelVal::BvHex(ref hb) = r_sat.model["base"] else { panic!("missing base") };
    let ModelVal::BvHex(ref hl) = r_sat.model["len"] else { panic!("missing len") };
    let vb = u64::from_str_radix(&hb[2..], 16).unwrap();
    let vl = u64::from_str_radix(&hl[2..], 16).unwrap();
    assert!(
        vb <= 256 && vl <= 16 && vb + vl == 261,
        "SAT model violated Family-5 precondition bounds: base={vb}, len={vl}"
    );
}

#[test]
fn smt2_qf_abv_read_over_write_and_lazy_cegar_ackermann() {
    // 1. Read-over-write exact hit -> UNSAT (0 congruence pairs, 0 muxes).
    let q_hit = r#"
(set-logic QF_ABV)
(declare-fun |mem| () (Array (_ BitVec 64) (_ BitVec 8)))
(declare-fun |addr| () (_ BitVec 64))
(declare-fun |val| () (_ BitVec 8))
(define-fun m1 () (Array (_ BitVec 64) (_ BitVec 8)) (store |mem| |addr| |val|))
(assert (distinct (select m1 |addr|) |val|))
(check-sat)
"#;
    assert_eq!(solve_smt2(q_hit, 5000, false, true).unwrap().status, SolveStatus::Unsat);

    // 2. Read-over-write non-aliasing via RingPoly::diff_const (`base+4 != base+8` mod 2^64)!
    //    `select(store(mem, base+4, v), base+8) == select(mem, base+8)` -> UNSAT with 0 mux gates!
    let q_noalias = r#"
(set-logic QF_ABV)
(declare-fun |mem| () (Array (_ BitVec 64) (_ BitVec 8)))
(declare-fun |base| () (_ BitVec 64))
(declare-fun |v| () (_ BitVec 8))
(define-fun a4 () (_ BitVec 64) (bvadd |base| (_ bv4 64)))
(define-fun a8 () (_ BitVec 64) (bvadd |base| (_ bv8 64)))
(define-fun m1 () (Array (_ BitVec 64) (_ BitVec 8)) (store |mem| a4 |v|))
(assert (distinct (select m1 a8) (select |mem| a8)))
(check-sat)
"#;
    let r_na = solve_smt2(q_noalias, 5000, false, true).unwrap();
    assert_eq!(r_na.status, SolveStatus::Unsat);

    // 3. Symbolic aliasing across two stores + conditional `ite` array!
    let q_alias = r#"
(set-logic QF_ABV)
(declare-fun |m| () (Array (_ BitVec 32) (_ BitVec 8)))
(declare-fun |a| () (_ BitVec 32))
(declare-fun |b| () (_ BitVec 32))
(declare-fun |c| () (_ BitVec 32))
(declare-fun |v1| () (_ BitVec 8))
(declare-fun |v2| () (_ BitVec 8))
(declare-fun |cond| () Bool)
(define-fun m1 () (Array (_ BitVec 32) (_ BitVec 8)) (store |m| |a| |v1|))
(define-fun m2 () (Array (_ BitVec 32) (_ BitVec 8)) (ite |cond| (store m1 |b| |v2|) m1))
(assert |cond|)
(assert (distinct |c| |b|))
(assert (= |c| |a|))
(assert (distinct (select m2 |c|) |v1|))
(check-sat)
"#;
    assert_eq!(solve_smt2(q_alias, 5000, false, true).unwrap().status, SolveStatus::Unsat);

    // 4. Multi-read lazy CEGAR congruence UNSAT: `i == j /\ select(m, i) != select(m, j)`.
    let q_cong_unsat = r#"
(set-logic QF_ABV)
(declare-fun |m| () (Array (_ BitVec 64) (_ BitVec 8)))
(declare-fun |i| () (_ BitVec 64))
(declare-fun |j| () (_ BitVec 64))
(assert (= |i| |j|))
(assert (distinct (select |m| |i|) (select |m| |j|)))
(check-sat)
"#;
    assert_eq!(solve_smt2(q_cong_unsat, 5000, false, true).unwrap().status, SolveStatus::Unsat);

    // 5. Multi-read lazy CEGAR congruence SAT: `select(m, i) != select(m, j)` MUST force `i != j`!
    let q_cong_sat = r#"
(set-logic QF_ABV)
(declare-fun |m| () (Array (_ BitVec 16) (_ BitVec 8)))
(declare-fun |i| () (_ BitVec 16))
(declare-fun |j| () (_ BitVec 16))
(assert (distinct (select |m| |i|) (select |m| |j|)))
(check-sat)
"#;
    let r_cs = solve_smt2(q_cong_sat, 5000, true, true).unwrap();
    assert_eq!(r_cs.status, SolveStatus::Sat);
    let ModelVal::BvHex(ref hi) = r_cs.model["i"] else { panic!("missing i") };
    let ModelVal::BvHex(ref hj) = r_cs.model["j"] else { panic!("missing j") };
    assert_ne!(hi, hj, "congruence violated in SAT model: i={hi}, j={hj}");

    // 6. Bool-valued array `(Array (_ BitVec 16) Bool)`.
    let q_bool_arr = r#"
(set-logic QF_ABV)
(declare-const bm (Array (_ BitVec 16) Bool))
(declare-const p (_ BitVec 16))
(declare-const q (_ BitVec 16))
(define-fun bm1 () (Array (_ BitVec 16) Bool) (store bm p true))
(assert (= p q))
(assert (not (select bm1 q)))
(check-sat)
"#;
    assert_eq!(solve_smt2(q_bool_arr, 5000, false, true).unwrap().status, SolveStatus::Unsat);
}

#[test]
fn smt2_qf_ufbv_check_assumptions_and_abduce_guard() {
    use pare_bv_sat::json_cli::{handle_request_json, parse_json};
    use pare_bv_sat::smt2_parser::abduce_interval_guard;

    // 1. Transitive UF congruence UNSAT: `f(a)=b /\ f(b)=c /\ a=b /\ b!=c`.
    let q_uf_trans = r#"
(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 32)) (_ BitVec 32))
(declare-const a (_ BitVec 32))
(declare-const b (_ BitVec 32))
(declare-const c (_ BitVec 32))
(assert (= (f a) b))
(assert (= (f b) c))
(assert (= a b))
(assert (distinct b c))
(check-sat)
"#;
    assert_eq!(solve_smt2(q_uf_trans, 5000, false, true).unwrap().status, SolveStatus::Unsat);

    // 2. UF congruence SAT: `f(x, z) != f(y, z)` MUST yield `x != y`!
    let q_uf_sat = r#"
(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 16) (_ BitVec 16)) (_ BitVec 16))
(declare-const x (_ BitVec 16))
(declare-const y (_ BitVec 16))
(declare-const z (_ BitVec 16))
(assert (distinct (f x z) (f y z)))
(check-sat)
"#;
    let r_ufs = solve_smt2(q_uf_sat, 5000, true, true).unwrap();
    assert_eq!(r_ufs.status, SolveStatus::Sat);
    let ModelVal::BvHex(ref hx) = r_ufs.model["x"] else { panic!("missing x") };
    let ModelVal::BvHex(ref hy) = r_ufs.model["y"] else { panic!("missing y") };
    assert_ne!(hx, hy, "UF congruence violated in SAT model: x={hx}, y={hy}");

    // 3. Combined QF_AUFBV + bvsmod!
    let q_aufbv = r#"
(set-logic QF_AUFBV)
(declare-fun mem () (Array (_ BitVec 32) (_ BitVec 8)))
(declare-fun h ((_ BitVec 8)) (_ BitVec 8))
(declare-const ptr (_ BitVec 32))
(declare-const x (_ BitVec 8))
(define-fun r () (_ BitVec 8) (bvsmod x (_ bv5 8)))
(define-fun m1 () (Array (_ BitVec 32) (_ BitVec 8)) (store mem ptr r))
(assert (distinct (h (select m1 ptr)) (h (bvsmod x (_ bv5 8)))))
(check-sat)
"#;
    assert_eq!(solve_smt2(q_aufbv, 5000, false, true).unwrap().status, SolveStatus::Unsat);

    // 4. JSON `check_assumptions` on one shared QF_AUFBV base contract (with frame isolation!).
    let req = r##"{
        "cmd": "check_assumptions",
        "smt2": "(set-logic QF_AUFBV)(declare-fun mem () (Array (_ BitVec 32) (_ BitVec 8)))(declare-fun m2 () (Array (_ BitVec 32) (_ BitVec 8)))(declare-fun f ((_ BitVec 8)) (_ BitVec 8))(declare-const a (_ BitVec 32))(declare-const b (_ BitVec 32))(assert (bvule a (_ bv16 32)))",
        "queries": [
            "(and (= a b) (distinct (f (select mem a)) (f (select mem b))))",
            "(distinct (f (select mem a)) (f (select mem b)))",
            "(= mem m2)",
            "(bvugt a (_ bv16 32))"
        ],
        "timeout_ms": 5000,
        "produce_model": true
    }"##;
    let resp = parse_json(&handle_request_json(req, None)).unwrap();
    let obj = resp.as_obj().unwrap();
    assert!(obj["ok"].as_bool().unwrap());
    let results = obj["results"].as_array().unwrap();
    assert_eq!(results.len(), 4);
    assert_eq!(results[0].as_obj().unwrap()["status"].as_str().unwrap(), "unsat");
    assert_eq!(results[1].as_obj().unwrap()["status"].as_str().unwrap(), "sat");
    // Query 2 hits unsupported extensionality -> Unknown, and MUST NOT taint query 3!
    assert_eq!(results[2].as_obj().unwrap()["status"].as_str().unwrap(), "unknown");
    assert_eq!(results[3].as_obj().unwrap()["status"].as_str().unwrap(), "unsat");

    // 5. `abduce_guard`: exact 64-bit pointer no-wrap upper bound synthesis!
    //    Given `base <= 0x00007ffffffff000`, synthesize weakest `len <= hi` avoiding wrap `base + len < base`!
    //    Exact answer: `hi = 0xffff_ffff_ffff_ffff - 0x0000_7fff_ffff_f000 = 0xffff_8000_0000_0fff`!
    let base_ptr = r#"
(set-logic QF_BV)
(declare-const base (_ BitVec 64))
(declare-const len (_ BitVec 64))
(assert (bvule base #x00007ffffffff000))
"#;
    let ab = abduce_interval_guard(
        base_ptr,
        "(bvult (bvadd base len) base)",
        "len",
        "ule",
        5000,
    )
    .unwrap();
    assert_eq!(ab.status, "proved");
    assert!(ab.exact);
    assert_eq!(ab.bound, Some(0xffff_8000_0000_0fff));
    assert_eq!(
        ab.guard_smt2.as_deref(),
        Some("(bvule len #xffff800000000fff)")
    );

    // 6. `abduce_guard` JSON CLI with `"uge"` and `"nonzero"` modes!
    let ab_uge_req = r##"{
        "cmd": "abduce_guard",
        "smt2": "(set-logic QF_BV)(declare-const n (_ BitVec 16))",
        "bad": "(bvult n (_ bv100 16))",
        "var": "n",
        "mode": "uge",
        "timeout_ms": 5000
    }"##;
    let ab_uge = parse_json(&handle_request_json(ab_uge_req, None)).unwrap();
    let uobj = ab_uge.as_obj().unwrap();
    assert!(uobj["ok"].as_bool().unwrap());
    assert_eq!(uobj["status"].as_str().unwrap(), "proved");
    assert_eq!(uobj["bound"].as_u64().unwrap(), 100);
    assert_eq!(uobj["guard_smt2"].as_str().unwrap(), "(bvuge n #x0064)");

    // SMT-LIB2 `(x/d)*d + (x%d) == x` holds even at d == 0 -> status must be "always"!
    let ab_always_req = r##"{
        "cmd": "abduce_guard",
        "smt2": "(set-logic QF_BV)(declare-const x (_ BitVec 8))(declare-const d (_ BitVec 8))",
        "bad": "(distinct (bvadd (bvmul (bvudiv x d) d) (bvurem x d)) x)",
        "var": "d",
        "mode": "nonzero",
        "timeout_ms": 5000
    }"##;
    let ab_alw = parse_json(&handle_request_json(ab_always_req, None)).unwrap();
    assert_eq!(ab_alw.as_obj().unwrap()["status"].as_str().unwrap(), "always");

    // Whereas `bvurem(x, d) < d` fails ONLY at d == 0 -> must abduce `(distinct d #x00)`!
    let ab_nz_req = r##"{
        "cmd": "abduce_guard",
        "smt2": "(set-logic QF_BV)(declare-const x (_ BitVec 8))(declare-const d (_ BitVec 8))",
        "bad": "(bvuge (bvurem x d) d)",
        "var": "d",
        "mode": "nonzero",
        "timeout_ms": 5000
    }"##;
    let ab_nz = parse_json(&handle_request_json(ab_nz_req, None)).unwrap();
    let nobj = ab_nz.as_obj().unwrap();
    assert!(nobj["ok"].as_bool().unwrap());
    assert_eq!(nobj["status"].as_str().unwrap(), "proved");
    assert_eq!(nobj["guard_smt2"].as_str().unwrap(), "(distinct d #x00)");
}

#[test]
fn smt2_track_b_word_level_bvmul_sext_extract_ite_ashr_and_word_cuts() {
    // 1. Low-bit truncation of 64-bit sign_extend multiply == 32-bit multiply!
    let q_sext_trunc = r#"
(set-logic QF_BV)
(declare-const a (_ BitVec 32))
(declare-const b (_ BitVec 32))
(define-fun wide () (_ BitVec 64) (bvmul ((_ sign_extend 32) a) ((_ sign_extend 32) b)))
(assert (distinct ((_ extract 31 0) wide) (bvmul a b)))
(check-sat)
"#;
    let r1 = solve_smt2(q_sext_trunc, 5000, false, true).unwrap();
    assert_eq!(r1.status, SolveStatus::Unsat);
    assert!(r1.elapsed_us < 100_000, "sext+trunc bvmul took {} us", r1.elapsed_us);

    // 2. x86-64 `(x << 32) >>a 32` sign-extension inside 64-bit multiply!
    let q_ashr_mul = r#"
(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const y (_ BitVec 64))
(define-fun s1 () (_ BitVec 64) (bvashr (bvshl x (_ bv32 64)) (_ bv32 64)))
(define-fun s2 () (_ BitVec 64) ((_ sign_extend 32) ((_ extract 31 0) x)))
(assert (distinct (bvmul s1 y) (bvmul s2 y)))
(check-sat)
"#;
    let r2 = solve_smt2(q_ashr_mul, 5000, false, true).unwrap();
    assert_eq!(r2.status, SolveStatus::Unsat);
    assert!(r2.elapsed_us < 100_000, "ashr+shl bvmul took {} us", r2.elapsed_us);

    // 3. `bvmul` distributing across `ite(c, b1, b2)` vs `ite(!c, a*b2, a*b1)` + idempotent `ite(c,a,0)*ite(c,b,0)`!
    let q_ite_mul = r#"
(set-logic QF_BV)
(declare-const c Bool)
(declare-const a (_ BitVec 64))
(declare-const b1 (_ BitVec 64))
(declare-const b2 (_ BitVec 64))
(assert (or
  (distinct (bvmul a (ite c b1 b2)) (ite (not c) (bvmul a b2) (bvmul a b1)))
  (distinct (bvmul (ite c a (_ bv0 64)) (ite c b1 (_ bv0 64))) (ite c (bvmul a b1) (_ bv0 64)))
  (distinct (bvadd (bvmul a (bvnot b1)) a) (bvneg (bvmul a b1)))))
(check-sat)
"#;
    let r3 = solve_smt2(q_ite_mul, 5000, false, true).unwrap();
    assert_eq!(r3.status, SolveStatus::Unsat);
    assert!(r3.elapsed_us < 150_000, "ite+bvnot bvmul took {} us", r3.elapsed_us);

    // 4. Exact non-overflowing `bvlshr` & `bvashr` over constant-scaled polynomial sum!
    let q_shr_mul = r#"
(set-logic QF_BV)
(declare-const a (_ BitVec 16))
(declare-const b (_ BitVec 16))
(define-fun za () (_ BitVec 64) ((_ zero_extend 48) a))
(define-fun zb () (_ BitVec 64) ((_ zero_extend 48) b))
(define-fun scaled () (_ BitVec 64) (bvadd (bvmul za (_ bv8 64)) (bvmul zb (_ bv16 64))))
(assert (or
  (distinct (bvlshr scaled (_ bv3 64)) (bvadd za (bvmul zb (_ bv2 64))))
  (distinct (bvashr scaled (_ bv3 64)) (bvadd za (bvmul zb (_ bv2 64))))))
(check-sat)
"#;
    let r4 = solve_smt2(q_shr_mul, 5000, false, true).unwrap();
    assert_eq!(r4.status, SolveStatus::Unsat);
    assert!(r4.elapsed_us < 100_000, "shr scaled poly took {} us", r4.elapsed_us);

    // 5. Word-level internal cut proving BEFORE 64-bit `bvmul`:
    //    `((x | y) + (x & y)) * z == (x + y) * z` at 64 bits!
    //    Bitwise `(x | y) + (x & y)` doesn't ring-normalize, so word-level cut proving proves
    //    `(x | y) + (x & y) == x + y` in <1ms and unifies operands before Wallace bit-blasting!
    let q_word_cut = r#"
(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const y (_ BitVec 64))
(declare-const z (_ BitVec 64))
(define-fun s_old () (_ BitVec 64) (bvadd x y))
(define-fun s_new () (_ BitVec 64) (bvadd (bvor x y) (bvand x y)))
(assert (distinct (bvmul s_old z) (bvmul s_new z)))
(check-sat)
"#;
    let r5 = solve_smt2(q_word_cut, 5000, false, true).unwrap();
    assert_eq!(r5.status, SolveStatus::Unsat);
    assert!(r5.elapsed_us < 150_000, "word-cut 64b bvmul took {} us", r5.elapsed_us);

    // 6. Adversarial SAT mutants for soundness (must NEVER falsely prove UNSAT!).
    let q_mut_ite = r#"
(set-logic QF_BV)
(declare-const c Bool)
(declare-const a (_ BitVec 32))
(declare-const b1 (_ BitVec 32))
(declare-const b2 (_ BitVec 32))
(assert (distinct (bvmul a (ite c b1 b2)) (ite c (bvmul a b1) (bvadd (bvmul a b2) (_ bv1 32)))))
(check-sat)
"#;
    assert_eq!(solve_smt2(q_mut_ite, 5000, false, true).unwrap().status, SolveStatus::Sat);

    let q_mut_word = r#"
(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(declare-const y (_ BitVec 32))
(declare-const z (_ BitVec 32))
(define-fun s_old () (_ BitVec 32) (bvadd x y))
(define-fun s_new () (_ BitVec 32) (bvadd (bvor x y) (bvand x y) (_ bv1 32)))
(assert (distinct (bvmul s_old z) (bvmul s_new z)))
(check-sat)
"#;
    assert_eq!(solve_smt2(q_mut_word, 5000, false, true).unwrap().status, SolveStatus::Sat);
}

#[test]
fn smt2_track_b_avx512_coalesced_cut_plan_and_large_bitwise_ring_gate() {
    // 512-bit AVX-512 64x8-bit 2-stage byte miter -> 128 narrow 8-bit cuts!
    // Verifies:
    //  1) lifted MAX_CUTS (> 256 supported),
    //  2) COI-budget coalescing merges narrow 8-bit cuts into far fewer cut_plan scripts,
    //  3) EVERY coalesced cut_plan script is independently UNSAT!
    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    smt.push_str("(declare-fun |zmm_a| () (_ BitVec 512))\n");
    smt.push_str("(declare-fun |zmm_b| () (_ BitVec 512))\n");
    smt.push_str("(declare-fun |zmm_m| () (_ BitVec 512))\n");
    let mut ol = Vec::new();
    let mut nl = Vec::new();
    for i in 0..64 {
        let lo = i * 8;
        let hi = lo + 7;
        smt.push_str(&format!(
            "(define-fun a{i} () (_ BitVec 8) ((_ extract {hi} {lo}) |zmm_a|))\n\
             (define-fun b{i} () (_ BitVec 8) ((_ extract {hi} {lo}) |zmm_b|))\n\
             (define-fun m{i} () (_ BitVec 8) ((_ extract {hi} {lo}) |zmm_m|))\n\
             (define-fun o1_{i} () (_ BitVec 8) (bvor (bvand a{i} (bvnot m{i})) (bvand b{i} m{i})))\n\
             (define-fun n1_{i} () (_ BitVec 8) (bvxor a{i} (bvand m{i} (bvxor a{i} b{i}))))\n\
             (define-fun o2_{i} () (_ BitVec 8) (bvnot (bvxor o1_{i} #x5a)))\n\
             (define-fun n2_{i} () (_ BitVec 8) (bvxor n1_{i} #xa5))\n"
        ));
        ol.push(format!("o2_{i}"));
        nl.push(format!("n2_{i}"));
    }
    ol.reverse();
    nl.reverse();
    smt.push_str(&format!(
        "(define-fun old_zmm () (_ BitVec 512) (concat {}))\n\
         (define-fun new_zmm () (_ BitVec 512) (concat {}))\n\
         (assert (distinct old_zmm new_zmm))\n(check-sat)\n",
        ol.join(" "),
        nl.join(" ")
    ));

    let res = solve_smt2_with_cuts(&smt, 5000, false, true, true).unwrap();
    assert_eq!(res.status, SolveStatus::Unsat);
    assert!(res.cuts.len() >= 64, "expected >= 64 AVX-512 byte cuts, got {}", res.cuts.len());
    assert!(
        !res.cut_plan.is_empty() && res.cut_plan.len() < res.cuts.len() / 2,
        "expected coalesced cut_plan (< {} scripts), got {}",
        res.cuts.len() / 2,
        res.cut_plan.len()
    );
    for (idx, sub_smt) in res.cut_plan.iter().enumerate() {
        let sub_res = solve_smt2(sub_smt, 5000, false, true).unwrap();
        assert_eq!(
            sub_res.status,
            SolveStatus::Unsat,
            "AVX-512 coalesced cut_plan step {idx} failed:\n{sub_smt}"
        );
    }

    // Also test a >100 KB pure-bitwise/XOR SIMD miter (triggers the `enable_ring = false` fast path!).
    let mut big_smt = String::from("(set-logic QF_BV)\n(declare-fun |x| () (_ BitVec 64))\n(declare-fun |y| () (_ BitVec 64))\n");
    big_smt.push_str("(define-fun p0 () (_ BitVec 64) (bvxor |x| |y|))\n");
    big_smt.push_str("(define-fun q0 () (_ BitVec 64) (bvxor |y| |x|))\n");
    for i in 1..1100 {
        let prev = i - 1;
        let k = (i * 0x9e3779b9usize) & 0xffff;
        big_smt.push_str(&format!(
            "(define-fun p{i} () (_ BitVec 64) (bvxor p{prev} (_ bv{k} 64)))\n\
             (define-fun q{i} () (_ BitVec 64) (bvxor (_ bv{k} 64) q{prev}))\n"
        ));
    }
    big_smt.push_str("(assert (distinct p1099 q1099))\n(check-sat)\n");
    assert!(big_smt.len() > 100_000, "big_smt should exceed 100 KB gate threshold");
    let big_res = solve_smt2(&big_smt, 5000, false, true).unwrap();
    assert_eq!(big_res.status, SolveStatus::Unsat);
}

#[test]
fn aig_mux_blend_and_majority3_carry_sharing() {
    use pare_bv_sat::aig::{Circuit, Signal};
    use pare_bv_sat::bv::BvSolver;

    // 1. Exhaustively check all 8 sign/polarity combinations of De Morgan MUX and XOR-blend!
    let mut c = Circuit::new();
    let a = c.new_input();
    let b = c.new_input();
    let m = c.new_input();
    for fa in [false, true] {
        for fb in [false, true] {
            for fm in [false, true] {
                let sa = a.apply_inv(fa);
                let sb = b.apply_inv(fb);
                let sm = m.apply_inv(fm);
                let p = c.and(sa, sm.inv());
                let q = c.and(sb, sm);
                let dm_mux = c.or(p, q);
                let xor_ab = c.xor(sa, sb);
                let masked = c.and(sm, xor_ab);
                let xor_blend = c.xor(sa, masked);
                let direct_ite = c.ite(sm, sb, sa);
                assert_eq!(
                    dm_mux, direct_ite,
                    "De Morgan MUX must canonicalize to ITE (fa={fa}, fb={fb}, fm={fm})"
                );
                assert_eq!(
                    xor_blend, direct_ite,
                    "XOR blend must canonicalize to ITE (fa={fa}, fb={fb}, fm={fm})"
                );
            }
        }
    }

    // 2. Verify `(bvor (bvand a (bvnot m)) (bvand b m))` vs `(bvxor a (bvand m (bvxor a b)))`
    //    collapses structurally with 0 FRAIG SAT checks!
    let smt_blend = r#"
(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(declare-const m (_ BitVec 64))
(define-fun lhs () (_ BitVec 64) (bvor (bvand a (bvnot m)) (bvand b m)))
(define-fun rhs () (_ BitVec 64) (bvxor a (bvand m (bvxor a b))))
(assert (distinct lhs rhs))
(check-sat)
"#;
    let r = solve_smt2(smt_blend, 5000, false, true).unwrap();
    assert_eq!(r.status, SolveStatus::Unsat);
    assert_eq!(r.fraig_sat_checks, 0, "blend identity should collapse structurally in O(1)");

    // 3. Verify `bv_uge(a, b)` shares 100% of carry nodes with `bv_sub_borrow(a, b)`!
    let mut bvs = BvSolver::new(32);
    let va = bvs.var("a");
    let vb = bvs.var("b");
    let (_diff, borrow_out) = bvs.bv_sub_borrow(&va, &vb);
    let nodes_after_sub = bvs.circuit.num_nodes();
    let uge_out = bvs.bv_uge(&va, &vb);
    assert_eq!(uge_out, borrow_out, "bv_uge must produce the exact same Signal as bv_sub_borrow");
    assert_eq!(
        bvs.circuit.num_nodes(),
        nodes_after_sub,
        "bv_uge must allocate ZERO extra nodes after bv_sub_borrow"
    );
    assert_ne!(uge_out, Signal::FALSE);
}

#[test]
fn smt2_track_c_bvmul_exhaustive_div_and_wide_cut_plan() {
    use pare_bv_sat::smt2_parser::{CutPlanOptions, solve_smt2_with_options};

    // 1. Live `jpeg_decoder::color_convert_line_ycbcr` anatomy:
    //    3 x 8-bit inputs (24 free bits), opposite-sign 32-bit constant multipliers + `bvashr 20` + clamp!
    let q_jpeg = r#"
(set-logic QF_BV)
(declare-fun |stream1_0| () (_ BitVec 8))
(declare-fun |stream2_0| () (_ BitVec 8))
(declare-fun |stream3_0| () (_ BitVec 8))
(define-fun y () (_ BitVec 32) ((_ zero_extend 24) |stream1_0|))
(define-fun cb () (_ BitVec 32) (bvsub ((_ zero_extend 24) |stream2_0|) (_ bv128 32)))
(define-fun cr () (_ BitVec 32) (bvsub ((_ zero_extend 24) |stream3_0|) (_ bv128 32)))
;; Scalar side: y * 2^20 - cb * 360857 - cr * 748830 + 2^19
(define-fun t0 () (_ BitVec 32) (bvshl y (_ bv20 32)))
(define-fun t1 () (_ BitVec 32) (bvmul cr (_ bv748830 32)))
(define-fun t2 () (_ BitVec 32) (bvmul cb (_ bv360857 32)))
(define-fun t9 () (_ BitVec 32) (bvadd (bvsub (bvsub t0 t1) t2) (_ bv524288 32)))
(define-fun t10 () (_ BitVec 32) (bvashr t9 (_ bv20 32)))
(define-fun s_clamped () (_ BitVec 32)
  (ite (bvslt t10 (_ bv0 32)) (_ bv0 32) (ite (bvsgt t10 (_ bv255 32)) (_ bv255 32) t10)))
;; AVX2 side: negated constants (2^32 - 748830 = 4294218466, 2^32 - 360857 = 4294606439) + bvadd!
(define-fun t55 () (_ BitVec 32) (bvmul cr (_ bv4294218466 32)))
(define-fun t56 () (_ BitVec 32) (bvmul cb (_ bv4294606439 32)))
(define-fun t59 () (_ BitVec 32) (bvadd (bvadd (bvadd t0 t55) t56) (_ bv524288 32)))
(define-fun t60 () (_ BitVec 32) (bvashr t59 (_ bv20 32)))
(define-fun v_clamped () (_ BitVec 32)
  (ite (bvslt t60 (_ bv0 32)) (_ bv0 32) (ite (bvsgt t60 (_ bv255 32)) (_ bv255 32) t60)))
(assert (distinct s_clamped v_clamped))
(check-sat)
"#;
    let r_jpeg = solve_smt2(q_jpeg, 5000, false, true).unwrap();
    assert_eq!(r_jpeg.status, SolveStatus::Unsat);
    assert!(
        r_jpeg.elapsed_us < 20_000,
        "jpeg_decoder YCbCr should solve in < 20ms, got {} us",
        r_jpeg.elapsed_us
    );
    // Mutant: off-by-1 constant in AVX2 side -> MUST be SAT with verified model!
    let q_jpeg_bug = q_jpeg.replace("_ bv4294218466 32", "_ bv4294218465 32");
    let r_jpeg_bug = solve_smt2(&q_jpeg_bug, 5000, true, true).unwrap();
    assert_eq!(r_jpeg_bug.status, SolveStatus::Sat);

    // 2. 16-bit magic-constant division (`x / 10 == (zext(x) * 52429) >> 19` for all 16-bit `x`):
    //    Non-algebraic (shift after mul) -> cracked instantaneously by 256-bit exhaustive evaluator!
    let q_magic16 = r#"
(set-logic QF_BV)
(declare-const x (_ BitVec 16))
(define-fun q_div () (_ BitVec 16) (bvudiv x (_ bv10 16)))
(define-fun q_mag () (_ BitVec 16)
  ((_ extract 15 0) (bvlshr (bvmul ((_ zero_extend 16) x) (_ bv52429 32)) (_ bv19 32))))
(assert (distinct q_div q_mag))
(check-sat)
"#;
    let r_mag = solve_smt2(q_magic16, 5000, false, true).unwrap();
    assert_eq!(r_mag.status, SolveStatus::Unsat);
    assert!(
        r_mag.elapsed_us < 20_000,
        "16-bit magic division should solve in < 20ms, got {} us",
        r_mag.elapsed_us
    );
    let q_magic16_bug = q_magic16.replace("_ bv52429 32", "_ bv52428 32");
    let r_mag_bug = solve_smt2(&q_magic16_bug, 5000, true, true).unwrap();
    assert_eq!(r_mag_bug.status, SolveStatus::Sat);
    let ModelVal::BvHex(ref hx) = r_mag_bug.model["x"] else {
        panic!("expected hex model for x");
    };
    let xv = u64::from_str_radix(&hx[2..], 16).unwrap();
    assert_ne!(xv / 10, (xv * 52428) >> 19, "exhaustive SAT model must be a true counterexample!");

    // 3. Pure 64-bit >64-term polynomial (`(a0+a1+a2+a3)*(b0+b1+b2+b3)*(c0+c1+c2+c3)` -> 64 terms,
    //    plus extra terms -> > 64 terms, verifying lifted MAX_RING_TERMS = 256!):
    let q_poly_big = r#"
(set-logic QF_BV)
(declare-const a0 (_ BitVec 64)) (declare-const a1 (_ BitVec 64))
(declare-const a2 (_ BitVec 64)) (declare-const a3 (_ BitVec 64))
(declare-const b0 (_ BitVec 64)) (declare-const b1 (_ BitVec 64))
(declare-const b2 (_ BitVec 64)) (declare-const b3 (_ BitVec 64))
(define-fun s1 () (_ BitVec 64) (bvadd a0 (bvadd a1 (bvadd a2 (bvadd a3 (_ bv1 64))))))
(define-fun s2 () (_ BitVec 64) (bvadd b0 (bvadd b1 (bvadd b2 (bvadd b3 (_ bv3 64))))))
(define-fun lhs () (_ BitVec 64) (bvmul (bvmul s1 s2) (bvadd a0 (bvadd b0 (_ bv7 64)))))
(define-fun rhs () (_ BitVec 64)
  (bvadd (bvmul (bvmul s1 s2) a0)
         (bvadd (bvmul (bvmul s2 s1) b0)
                (bvmul (_ bv7 64) (bvmul s2 s1)))))
(assert (distinct lhs rhs))
(check-sat)
"#;
    let r_poly = solve_smt2(q_poly_big, 5000, false, true).unwrap();
    assert_eq!(r_poly.status, SolveStatus::Unsat);
    assert!(
        r_poly.elapsed_us < 250_000,
        "high-term 64-bit polynomial should collapse in < 250ms, got {} us",
        r_poly.elapsed_us
    );

    // 4. Word-level `bvudiv`/`bvurem`/`bvsdiv`/`bvsrem` quotient-remainder identities (32-bit & 64-bit!):
    let q_div_id = r#"
(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(assert (distinct (bvadd (bvmul (bvudiv a b) b) (bvurem a b)) a))
(check-sat)
"#;
    let r_div_id = solve_smt2(q_div_id, 5000, false, true).unwrap();
    assert_eq!(r_div_id.status, SolveStatus::Unsat);
    assert!(
        r_div_id.elapsed_us < 50_000,
        "64-bit (a/b)*b + a%b == a should collapse in < 50ms, got {} us",
        r_div_id.elapsed_us
    );

    let q_sdiv_id = r#"
(set-logic QF_BV)
(declare-const a (_ BitVec 32))
(declare-const b (_ BitVec 32))
(assert (distinct (bvadd (bvmul (bvsdiv a b) b) (bvsrem a b)) a))
(check-sat)
"#;
    assert_eq!(
        solve_smt2(q_sdiv_id, 5000, false, true).unwrap().status,
        SolveStatus::Unsat
    );

    let q_euclid = r#"
(set-logic QF_BV)
(declare-const q (_ BitVec 32))
(declare-const d (_ BitVec 32))
(declare-const r (_ BitVec 32))
(assert (bvule q (_ bv1000 32)))
(assert (bvuge d (_ bv10 32)))
(assert (bvule d (_ bv100 32)))
(assert (bvult r (_ bv10 32)))
(assert (distinct (bvudiv (bvadd (bvmul q d) r) d) q))
(check-sat)
"#;
    assert_eq!(
        solve_smt2(q_euclid, 5000, false, true).unwrap().status,
        SolveStatus::Unsat
    );

    // 5. Exhaustive 8-bit check of narrow sign-extended constant multiplication across
    //    negative/positive/power-of-two constants (including -1, -748830, 0x80000000)!
    for c in [0u32, 1, 2, 3, 0x8000_0000, 0xFFFF_FFFF, 0xFFFF_FFFC, 748_830, 4_294_218_466] {
        let q_sext_c = format!(
            "(set-logic QF_BV)\n\
             (declare-const x (_ BitVec 8))\n\
             (define-fun sx () (_ BitVec 32) ((_ sign_extend 24) x))\n\
             (define-fun prod () (_ BitVec 32) (bvmul sx (_ bv{c} 32)))\n\
             (define-fun ref () (_ BitVec 32) (bvmul (_ bv{c} 32) (ite (= ((_ extract 7 7) x) #b1) (bvor #xffffff00 ((_ zero_extend 24) x)) ((_ zero_extend 24) x))))\n\
             (assert (distinct prod ref))\n(check-sat)\n"
        );
        assert_eq!(
            solve_smt2(&q_sext_c, 5000, false, true).unwrap().status,
            SolveStatus::Unsat,
            "sext const mul mismatch for c={c:#x}"
        );
    }

    // 6. Configurable wide-lane `cut_plan` coalescing (`coalesce_lane_group = 4` vs `1`):
    let mut smt_w = String::from(
        "(set-logic QF_BV)\n(declare-fun |a| () (_ BitVec 512))\n(declare-fun |b| () (_ BitVec 512))\n",
    );
    let (mut ol, mut nl) = (Vec::new(), Vec::new());
    for i in 0..16 {
        let (lo, hi) = (i * 32, i * 32 + 31);
        smt_w.push_str(&format!(
            "(define-fun a{i} () (_ BitVec 32) ((_ extract {hi} {lo}) |a|))\n\
             (define-fun b{i} () (_ BitVec 32) ((_ extract {hi} {lo}) |b|))\n\
             (define-fun mn{i} () (_ BitVec 32) (ite (bvult a{i} b{i}) a{i} b{i}))\n\
             (define-fun ss{i} () (_ BitVec 32) (ite (bvult a{i} b{i}) (_ bv0 32) (bvsub a{i} b{i})))\n\
             (define-fun r{i} () (_ BitVec 32) (bvadd mn{i} ss{i}))\n\
             (define-fun o{i} () (_ BitVec 32) (bvand r{i} b{i}))\n\
             (define-fun n{i} () (_ BitVec 32) (bvand a{i} b{i}))\n"
        ));
        ol.push(format!("o{i}"));
        nl.push(format!("n{i}"));
    }
    ol.reverse();
    nl.reverse();
    smt_w.push_str(&format!(
        "(define-fun old_z () (_ BitVec 512) (concat {}))\n\
         (define-fun new_z () (_ BitVec 512) (concat {}))\n\
         (assert (distinct old_z new_z))\n(check-sat)\n",
        ol.join(" "),
        nl.join(" ")
    ));
    let r_iso = solve_smt2_with_options(
        &smt_w,
        5000,
        false,
        true,
        true,
        0,
        CutPlanOptions {
            coalesce_lane_group: 1,
            coalesce_max_steps: 0,
            ..CutPlanOptions::default()
        },
    )
    .unwrap();
    let r_grp = solve_smt2_with_options(
        &smt_w,
        5000,
        false,
        true,
        true,
        0,
        CutPlanOptions {
            coalesce_lane_group: 4,
            coalesce_max_steps: 0,
            ..CutPlanOptions::default()
        },
    )
    .unwrap();
    assert_eq!(r_iso.status, SolveStatus::Unsat);
    assert_eq!(r_grp.status, SolveStatus::Unsat);
    assert!(
        r_grp.cut_plan.len() < r_iso.cut_plan.len() / 2,
        "coalesce_lane_group=4 should cut plan steps by >2x: grp={} vs iso={}",
        r_grp.cut_plan.len(),
        r_iso.cut_plan.len()
    );
    for (idx, step) in r_grp.cut_plan.iter().enumerate() {
        assert_eq!(
            solve_smt2(step, 5000, false, true).unwrap().status,
            SolveStatus::Unsat,
            "wide-coalesced cut_plan step {idx} must be UNSAT"
        );
    }
}

#[test]
fn cegis_synth_x86_vpternlog_gfni_vpshufb_pclmul_magicdiv_and_unsat() {
    use pare_bv_sat::json_cli::{handle_request_json, parse_json};
    use pare_bv_sat::smt2_parser::{CegisSynthRequest, SynthVar, cegis_synth};

    // 1. VPTERNLOGD imm8 synthesis: majority(a, b, c) -> 0xE8
    let vpternlog_sketch = r#"
(define-fun vptern ((imm (_ BitVec 8)) (a (_ BitVec 1)) (b (_ BitVec 1)) (c (_ BitVec 1))) (_ BitVec 1)
  (let ((idx ((_ zero_extend 5) (concat a (concat b c)))))
    ((_ extract 0 0) (bvlshr imm idx))))
(vptern imm a b c)
"#;
    let r_maj = cegis_synth(&CegisSynthRequest {
        params: vec![SynthVar { name: "imm".into(), width: 8 }],
        inputs: vec![
            SynthVar { name: "a".into(), width: 1 },
            SynthVar { name: "b".into(), width: 1 },
            SynthVar { name: "c".into(), width: 1 },
        ],
        helpers_smt2: String::new(),
        param_constraints_smt2: String::new(),
        precond_smt2: String::new(),
        spec_smt2: "(bvor (bvand a b) (bvor (bvand a c) (bvand b c)))".into(),
        sketch_smt2: vpternlog_sketch.into(),
        seed_inputs: Vec::new(),
        max_rounds: 32,
        timeout_ms: 5_000,
        max_threads: 0,
    })
    .unwrap();
    assert_eq!(r_maj.status, SolveStatus::Sat);
    assert_eq!(r_maj.params["imm"], ModelVal::BvHex("0xe8".to_string()));

    // 2. GFNI `vgf2p8affineqb` 8x8 GF(2) affine matrix (BV64) + imm8 (BV8):
    //    Synthesize bit-reverse(x) ^ 0x5A!
    let mut gfni_rows = Vec::new();
    for row in 0..8usize {
        let base = row * 8;
        let mut terms = Vec::new();
        for col in 0..8usize {
            let mbit = format!("((_ extract {} {}) M)", base + col, base + col);
            let xbit = format!("((_ extract {} {}) x)", col, col);
            terms.push(format!("(bvand {mbit} {xbit})"));
        }
        let mut acc = terms[0].clone();
        for t in &terms[1..] {
            acc = format!("(bvxor {acc} {t})");
        }
        gfni_rows.push(format!("(bvxor {acc} ((_ extract {row} {row}) imm))"));
    }
    gfni_rows.reverse();
    let gfni_sketch = format!("(concat {})", gfni_rows.join(" "));
    let bitrev_spec = "(bvxor #x5a (concat ((_ extract 0 0) x) ((_ extract 1 1) x) ((_ extract 2 2) x) ((_ extract 3 3) x) ((_ extract 4 4) x) ((_ extract 5 5) x) ((_ extract 6 6) x) ((_ extract 7 7) x)))";
    let r_gfni = cegis_synth(&CegisSynthRequest {
        params: vec![
            SynthVar { name: "M".into(), width: 64 },
            SynthVar { name: "imm".into(), width: 8 },
        ],
        inputs: vec![SynthVar { name: "x".into(), width: 8 }],
        helpers_smt2: String::new(),
        param_constraints_smt2: String::new(),
        precond_smt2: String::new(),
        spec_smt2: bitrev_spec.into(),
        sketch_smt2: gfni_sketch.clone(),
        seed_inputs: Vec::new(),
        max_rounds: 32,
        timeout_ms: 5_000,
        max_threads: 0,
    })
    .unwrap();
    assert_eq!(r_gfni.status, SolveStatus::Sat);
    assert_eq!(r_gfni.params["imm"], ModelVal::BvHex("0x5a".to_string()));
    assert_eq!(
        r_gfni.params["M"],
        ModelVal::BvHex("0x0102040810204080".to_string())
    );

    // 3. Infeasible UNSAT proof: NO GFNI 8x8 GF(2) affine transform computes non-linear `x & (x >> 1)`!
    let r_unsat = cegis_synth(&CegisSynthRequest {
        params: vec![
            SynthVar { name: "M".into(), width: 64 },
            SynthVar { name: "imm".into(), width: 8 },
        ],
        inputs: vec![SynthVar { name: "x".into(), width: 8 }],
        helpers_smt2: String::new(),
        param_constraints_smt2: String::new(),
        precond_smt2: String::new(),
        spec_smt2: "(bvand x (bvlshr x #x01))".into(),
        sketch_smt2: gfni_sketch,
        seed_inputs: Vec::new(),
        max_rounds: 32,
        timeout_ms: 5_000,
        max_threads: 0,
    })
    .unwrap();
    assert_eq!(r_unsat.status, SolveStatus::Unsat);

    // 4. VPSHUFB 256-byte charset biclique (`lo_lut: BV128`, `hi_lut: BV128`) in predicate mode:
    //    Classify ASCII hex digits `'0'..'9'` (0x30..0x39) | `'A'..'F'` (0x41..0x46) | `'a'..'f'` (0x61..0x66).
    let lut_helper = r#"
(define-fun lut16 ((lut (_ BitVec 128)) (nib (_ BitVec 4))) (_ BitVec 8)
  ((_ extract 7 0) (bvlshr lut (bvshl ((_ zero_extend 124) nib) (_ bv3 128)))))
"#;
    let vpshufb_pred = r#"
(let ((in_set (or (and (bvuge c #x30) (bvule c #x39))
                  (and (bvuge c #x41) (bvule c #x46))
                  (and (bvuge c #x61) (bvule c #x66))))
      (lo (lut16 lo_lut ((_ extract 3 0) c)))
      (hi (lut16 hi_lut ((_ extract 7 4) c))))
  (= in_set (distinct (bvand lo hi) #x00)))
"#;
    let r_shuf = cegis_synth(&CegisSynthRequest {
        params: vec![
            SynthVar { name: "lo_lut".into(), width: 128 },
            SynthVar { name: "hi_lut".into(), width: 128 },
        ],
        inputs: vec![SynthVar { name: "c".into(), width: 8 }],
        helpers_smt2: lut_helper.into(),
        param_constraints_smt2: String::new(),
        precond_smt2: String::new(),
        spec_smt2: vpshufb_pred.into(),
        sketch_smt2: String::new(), // predicate mode!
        seed_inputs: Vec::new(),
        max_rounds: 64,
        timeout_ms: 10_000,
        max_threads: 0,
    })
    .unwrap();
    assert_eq!(r_shuf.status, SolveStatus::Sat);

    // 5. 64-bit PCLMUL / GF(2) shift-XOR constant synthesis across all 2^64 inputs!
    //    Sketch: `XOR_{i=0..7} (ite k[i] (x << i) 0)` == `(x << 5) ^ (x << 2) ^ x` -> `k = 0x25`!
    let mut clmul_terms = Vec::new();
    for i in 0..8usize {
        clmul_terms.push(format!(
            "(ite (= ((_ extract {i} {i}) k) #b1) (bvshl x (_ bv{i} 64)) (_ bv0 64))"
        ));
    }
    let mut clmul_sketch = clmul_terms[0].clone();
    for t in &clmul_terms[1..] {
        clmul_sketch = format!("(bvxor {clmul_sketch} {t})");
    }
    let r_clmul = cegis_synth(&CegisSynthRequest {
        params: vec![SynthVar { name: "k".into(), width: 8 }],
        inputs: vec![SynthVar { name: "x".into(), width: 64 }],
        helpers_smt2: String::new(),
        param_constraints_smt2: String::new(),
        precond_smt2: String::new(),
        spec_smt2: "(bvxor (bvshl x (_ bv5 64)) (bvxor (bvshl x (_ bv2 64)) x))".into(),
        sketch_smt2: clmul_sketch,
        seed_inputs: Vec::new(),
        max_rounds: 16,
        timeout_ms: 5_000,
        max_threads: 0,
    })
    .unwrap();
    assert_eq!(r_clmul.status, SolveStatus::Sat);
    assert_eq!(r_clmul.params["k"], ModelVal::BvHex("0x25".to_string()));

    // 6. 16-bit magic-constant division synthesis via JSON RPC:
    //    `x / 10 == ((zext(x) * zext(M)) >> 19)[15:0]` for all u16 x -> M = 52429 (0x0cccd)!
    let req_json = r##"{
        "cmd": "cegis_synth",
        "params": [["M", 17]],
        "inputs": [{"name": "x", "width": 16}],
        "spec_smt2": "(bvudiv x (_ bv10 16))",
        "sketch_smt2": "((_ extract 15 0) (bvlshr (bvmul ((_ zero_extend 20) x) ((_ zero_extend 19) M)) (_ bv19 36)))",
        "seed_inputs": [{"x": 10}, {"x": 65535}, {"x": 9}, {"x": 65530}],
        "max_rounds": 32,
        "timeout_ms": 10000
    }"##;
    let resp = parse_json(&handle_request_json(req_json, None)).unwrap();
    let ro = resp.as_obj().unwrap();
    assert_eq!(ro["ok"].as_bool().unwrap(), true);
    assert_eq!(ro["status"].as_str().unwrap(), "sat");
    let m_hex = ro["params"].as_obj().unwrap()["M"].as_str().unwrap();
    assert_eq!(u32::from_str_radix(&m_hex[2..], 16).unwrap(), 52429);
}

#[test]
fn cegis_synth_rejects_ambiguous_bindings_and_ignored_assertions() {
    use pare_bv_sat::json_cli::{handle_request_json, parse_json};
    for extra in [
        r#""inputs":[["m",8]]"#,
        r#""helpers_smt2":"(assert false)""#,
        r#""helpers_smt2":"(define-fun m () Bool true)""#,
    ] {
        let req = format!(
            r#"{{"cmd":"cegis_synth","params":[["m",8]],"spec_smt2":"true",{extra}}}"#
        );
        let res = parse_json(&handle_request_json(&req, None)).unwrap();
        assert!(!res.as_obj().unwrap()["ok"].as_bool().unwrap());
    }
}

#[test]
fn abduce_guard_checks_feasibility_and_tightness() {
    use pare_bv_sat::smt2_parser::abduce_interval_guard;
    let guard = |base: &str, bad: &str, mode: &str| {
        abduce_interval_guard(
            &format!("(declare-const x (_ BitVec 8)){base}"),
            bad,
            "x",
            mode,
            5000,
        )
        .unwrap()
    };
    for mode in ["ule", "uge", "nonzero"] {
        let r = guard("(assert (= x #x02))(assert (= x #x03))", "false", mode);
        assert_eq!(r.status, "vacuous");
        assert!(!r.non_vacuous && r.guard_smt2.is_none());
    }
    for (base, bad, mode, k) in [
        ("(assert (bvuge x #x64))", "(bvugt x #x69)", "ule", 105),
        ("(assert (bvule x #x08))", "(bvult x #x07)", "uge", 7),
        ("", "(= x #x00)", "nonzero", 1),
    ] {
        let r = guard(base, bad, mode);
        assert_eq!((r.status, r.bound), ("proved", Some(k)));
        assert!(r.non_vacuous && r.exact);
    }
    for mode in ["ule", "uge", "nonzero"] {
        let r = guard("(assert (= x #x00))", "(= x #x00)", mode);
        assert_eq!(r.status, "unsatisfiable");
        assert!(!r.non_vacuous && r.guard_smt2.is_none());
    }
    let r = guard("", "false", "nonzero");
    assert_eq!(r.status, "always");
    assert!(r.non_vacuous);
}

#[test]
fn abduce_guard_relational_gap_and_headroom() {
    use pare_bv_sat::smt2_parser::abduce_guard;
    const BASE: &str = "(declare-const x (_ BitVec 8))(declare-const y (_ BitVec 8))";
    for (mode, bad, k) in [
        ("rel_ult", "(bvuge x y)", 0),
        ("rel_ule", "(bvugt x y)", 0),
        ("rel_ule", "(bvuge x y)", 1),
        ("rel_ult", "(or (bvuge x y) (bvule (bvsub y x) #x03))", 3),
        ("no_uadd_ovf", "(bvult (bvadd x y) x)", 0),
        (
            "no_uadd_ovf",
            "(or (bvult (bvadd x y) x) (bvugt (bvadd x y) #xf7))",
            8,
        ),
    ] {
        let r = abduce_guard(BASE, bad, "x", mode, Some("y"), 5000).unwrap();
        assert_eq!((r.status, r.bound), ("proved", Some(k)), "{r:?}");
        assert!(r.non_vacuous && r.exact);
    }
    assert!(abduce_guard(BASE, "false", "x", "rel_ult", None, 5000).is_err());
    assert!(
        abduce_guard(
            &format!("{BASE}(declare-const z (_ BitVec 7))"),
            "false",
            "x",
            "rel_ult",
            Some("z"),
            5000
        )
        .is_err()
    );
}

#[test]
fn abduce_invariant_bounded_and_relational_loops() {
    use pare_bv_sat::smt2_parser::{AbduceInvariantRequest, PhiVar, abduce_invariant};
    let phi = |a: &str, b: &str| PhiVar {
        name: a.into(),
        next_name: b.into(),
        width: 8,
    };
    let mut req = AbduceInvariantRequest {
        phi_vars: vec![phi("i", "ii")],
        base_smt2: "(declare-const n (_ BitVec 8))".into(),
        init_smt2: "(assert (= i #x00))".into(),
        step_smt2: "(= ii (bvadd i #x01))".into(),
        exit_smt2: "(bvuge i n)".into(),
        bad_smt2: "(bvugt i n)".into(),
        timeout_ms: 5000,
        ..Default::default()
    };
    let r = abduce_invariant(&req).unwrap();
    assert_eq!(r.status, "proved", "{r:?}");
    assert!(r.non_vacuous && r.predicates.contains(&"(bvule i n)".into()));
    req.base_smt2.clear();
    req.exit_smt2 = "(= i #x2a)".into();
    req.bad_smt2 = "(bvugt i #x2a)".into();
    assert_eq!(abduce_invariant(&req).unwrap().status, "proved");
    req.exit_smt2.clear();
    let r = abduce_invariant(&req).unwrap();
    assert_eq!(r.status, "failed");
    assert!(r.invariant_smt2.is_none() && r.non_vacuous);
    req.init_smt2 = "(assert (= i #x01))(assert (= i #x02))".into();
    let r = abduce_invariant(&req).unwrap();
    assert_eq!(r.status, "vacuous");
    assert!(!r.non_vacuous && r.invariant_smt2.is_none());

    req.phi_vars = vec![phi("lo", "lo2"), phi("hi", "hi2")];
    req.init_smt2 = "(bvult lo hi)".into();
    req.step_smt2 = "(and (bvult lo hi) (= lo2 (bvadd lo #x01)) (= hi2 hi))".into();
    req.bad_smt2 = "(bvugt lo hi)".into();
    let r = abduce_invariant(&req).unwrap();
    assert_eq!(r.status, "proved", "{r:?}");
    assert!(r.rounds >= 2 && r.predicates.contains(&"(bvule lo hi)".into()));
    assert!(!r.predicates.contains(&"(bvult lo hi)".into()));
}

#[test]
fn abduce_invariant_scope_and_fail_closed() {
    use pare_bv_sat::json_cli::{handle_request_json, parse_json};
    let run = |pred: &str, step: &str| {
        let req = format!(
            r##"{{
            "cmd":"abduce_invariant","phi_vars":[{{"name":"i","next_name":"ii","width":8}},["ix","ix2",8]],
            "init_smt2":"(and (= i #x00) (= ix #x01))",
            "step_smt2":"(and (= ii (bvadd i {step})) (= ix2 ix))",
            "bad_smt2":"(= ((_ extract 0 0) i) #b1)",
            "candidate_preds":["{pred}"]
        }}"##
        );
        parse_json(&handle_request_json(&req, None)).unwrap()
    };
    // Inner ii must not capture the next-state value of i.
    let pred = "(let ((ii #x00)) (= (bvand |i| ix) ii))";
    let r = run("(let ((ii #x00)) (= (bvand |i| #x01) ii))", "#x02");
    assert_eq!(r.as_obj().unwrap()["status"].as_str().unwrap(), "proved");
    let r = run(pred, "#x01");
    assert_eq!(r.as_obj().unwrap()["status"].as_str().unwrap(), "failed");
    for pred in ["(= i ii)", "true false", "(= i #x00) (assert false)"] {
        assert!(!run(pred, "#x01").as_obj().unwrap()["ok"].as_bool().unwrap());
    }
}

#[test]
fn abduce_invariant_rejects_hidden_assumptions_and_checks_empty_conjunction() {
    use pare_bv_sat::smt2_parser::{AbduceInvariantRequest, PhiVar, abduce_invariant};
    let mut req = AbduceInvariantRequest {
        phi_vars: vec![PhiVar { name: "i".into(), next_name: "j".into(), width: 8 }],
        init_smt2: "true".into(),
        step_smt2: "(= j (bvadd i #x01))".into(),
        bad_smt2: "false".into(),
        timeout_ms: 5000,
        ..Default::default()
    };
    let ok = abduce_invariant(&req).unwrap();
    assert_eq!(ok.invariant_smt2.as_deref(), Some("true"));
    assert!(ok.predicates.is_empty() && ok.non_vacuous);
    for base in [
        "(declare-const i (_ BitVec 16))",
        "(assert (= i #x00))",
        "(define-fun hidden () Bool (= j #x00))",
    ] {
        req.base_smt2 = base.into();
        assert!(abduce_invariant(&req).is_err());
    }
    req.base_smt2 = "(declare-const unsupported Int)".into();
    let unknown = abduce_invariant(&req).unwrap();
    assert_eq!(unknown.status, "unknown");
    assert!(unknown.invariant_smt2.is_none());
}

fn build_deep_multistage_blend_smt2(lanes: usize, stages: usize) -> String {
    let w_tot = lanes * 32;
    let mut s = format!(
        "(set-logic QF_BV)\n\
         (declare-fun |v0| () (_ BitVec {w_tot}))\n\
         (declare-fun |v1| () (_ BitVec {w_tot}))\n\
         (declare-fun |vm| () (_ BitVec {w_tot}))\n"
    );
    let mut ol = Vec::with_capacity(lanes);
    let mut nl = Vec::with_capacity(lanes);
    for lane in 0..lanes {
        let lo = lane * 32;
        let hi = lo + 31;
        s.push_str(&format!(
            "(define-fun a_{lane} () (_ BitVec 32) ((_ extract {hi} {lo}) |v0|))\n\
             (define-fun b_{lane} () (_ BitVec 32) ((_ extract {hi} {lo}) |v1|))\n\
             (define-fun m_{lane} () (_ BitVec 32) ((_ extract {hi} {lo}) |vm|))\n\
             (define-fun o_{lane}_0 () (_ BitVec 32) a_{lane})\n\
             (define-fun n_{lane}_0 () (_ BitVec 32) a_{lane})\n"
        ));
        for st in 1..=stages {
            let p = st - 1;
            let k: u32 = ((0x9E37_79B9u64 * (lane as u64 + 1) + 0x7F4A_7C15u64 * st as u64)
                & 0xFFFF_FFFF) as u32;
            s.push_str(&format!(
                "(define-fun ob_{lane}_{st} () (_ BitVec 32) \
                 (bvor (bvand o_{lane}_{p} (bvnot m_{lane})) (bvand b_{lane} m_{lane})))\n\
                 (define-fun o_{lane}_{st} () (_ BitVec 32) (bvxor ob_{lane}_{st} (_ bv{k} 32)))\n\
                 (define-fun nb_{lane}_{st} () (_ BitVec 32) \
                 (bvxor n_{lane}_{p} (bvand m_{lane} (bvxor n_{lane}_{p} b_{lane}))))\n\
                 (define-fun n_{lane}_{st} () (_ BitVec 32) (bvxor nb_{lane}_{st} (_ bv{k} 32)))\n"
            ));
        }
        ol.push(format!("o_{lane}_{stages}"));
        nl.push(format!("n_{lane}_{stages}"));
    }
    ol.reverse();
    nl.reverse();
    s.push_str(&format!(
        "(define-fun old_out () (_ BitVec {w_tot}) (concat {}))\n\
         (define-fun new_out () (_ BitVec {w_tot}) (concat {}))\n\
         (assert (distinct old_out new_out))\n(check-sat)\n",
        ol.join(" "),
        nl.join(" ")
    ));
    s
}

#[test]
fn cut_plan_hard_cap_steps_bytes_legacy_and_ping_capability() {
    use pare_bv_sat::json_cli::{Json, handle_request_json, parse_json};
    use pare_bv_sat::smt2_parser::{CutPlanOptions, solve_smt2_with_options};

    // 1. `ping` advertises `"cut_plan_hard_cap": true`.
    let ping = parse_json(&handle_request_json(r#"{"cmd":"ping"}"#, None)).unwrap();
    let pobj = ping.as_obj().unwrap();
    assert_eq!(pobj.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(pobj.get("cut_plan_hard_cap"), Some(&Json::Bool(true)));

    // 2. Deep 4-lane x 60-stage miter (60 sequential semantic waves > 48).
    let q = build_deep_multistage_blend_smt2(4, 60);

    // 2a. Legacy mode (`hard_max_cut_steps = 0, max_cut_plan_bytes = 0`): unbounded, NOT capped.
    let r_legacy = solve_smt2_with_options(
        &q,
        15_000,
        false,
        true,
        true,
        1,
        CutPlanOptions {
            coalesce_lane_group: 4,
            coalesce_max_steps: 48,
            hard_max_cut_steps: 0,
            max_cut_plan_bytes: 0,
        },
    )
    .unwrap();
    assert_eq!(r_legacy.status, SolveStatus::Unsat);
    assert!(!r_legacy.cut_plan_capped);
    assert!(
        r_legacy.cut_plan.len() > 48,
        "legacy soft coalesce_max_steps=48 on 60 sequential stages should exceed 48 steps, got {}",
        r_legacy.cut_plan.len()
    );
    let legacy_bytes: usize = r_legacy.cut_plan.iter().map(String::len).sum();

    // 2b. Opt-in `hard_max_cut_steps = 48`: strictly <= 48 steps, every step independently UNSAT,
    //     and frontier abstraction drastically slashes total byte size!
    let r_cap48 = solve_smt2_with_options(
        &q,
        15_000,
        false,
        true,
        true,
        1,
        CutPlanOptions {
            coalesce_lane_group: 4,
            coalesce_max_steps: 48,
            hard_max_cut_steps: 48,
            max_cut_plan_bytes: 524_288,
        },
    )
    .unwrap();
    assert_eq!(r_cap48.status, SolveStatus::Unsat);
    assert!(
        r_cap48.cut_plan_capped,
        "striding 60 stages to <= 48 steps must set cut_plan_capped"
    );
    assert!(
        r_cap48.cut_plan.len() >= 2 && r_cap48.cut_plan.len() <= 48,
        "expected 2..=48 steps, got {}",
        r_cap48.cut_plan.len()
    );
    let cap48_bytes: usize = r_cap48.cut_plan.iter().map(String::len).sum();
    assert!(cap48_bytes <= 524_288);
    assert!(
        cap48_bytes * 4 < legacy_bytes,
        "frontier abstraction should shrink bytes >4x: cap48={cap48_bytes} vs legacy={legacy_bytes}"
    );
    for (idx, step) in r_cap48.cut_plan.iter().enumerate() {
        let chk = solve_smt2(step, 5_000, false, true).unwrap();
        assert_eq!(
            chk.status,
            SolveStatus::Unsat,
            "hard-capped cut_plan step {idx} failed independent verification:\n{step}"
        );
    }

    // 2c. Tight `hard_max_cut_steps = 8`: strictly <= 8 steps, all steps UNSAT!
    let r_cap8 = solve_smt2_with_options(
        &q,
        15_000,
        false,
        true,
        true,
        1,
        CutPlanOptions {
            coalesce_lane_group: 4,
            coalesce_max_steps: 8,
            hard_max_cut_steps: 8,
            max_cut_plan_bytes: 0,
        },
    )
    .unwrap();
    assert_eq!(r_cap8.status, SolveStatus::Unsat);
    assert!(r_cap8.cut_plan_capped);
    assert!(r_cap8.cut_plan.len() >= 2 && r_cap8.cut_plan.len() <= 8);
    for (idx, step) in r_cap8.cut_plan.iter().enumerate() {
        assert_eq!(
            solve_smt2(step, 5_000, false, true).unwrap().status,
            SolveStatus::Unsat,
            "hard_max_cut_steps=8 step {idx} failed verification"
        );
    }

    // 2d. `hard_max_cut_steps = 1`: impossible to fit a valid >=2-step plan -> clean empty + capped!
    let r_cap1 = solve_smt2_with_options(
        &q,
        15_000,
        false,
        true,
        true,
        1,
        CutPlanOptions {
            coalesce_lane_group: 4,
            coalesce_max_steps: 48,
            hard_max_cut_steps: 1,
            max_cut_plan_bytes: 0,
        },
    )
    .unwrap();
    assert_eq!(r_cap1.status, SolveStatus::Unsat);
    assert!(r_cap1.cut_plan.is_empty());
    assert!(r_cap1.cut_plan_capped);
    assert!(!r_cap1.cuts.is_empty());

    // 2e. `max_cut_plan_bytes` early abort: budget smaller than emitted bytes -> empty + capped!
    let r_byte_abort = solve_smt2_with_options(
        &q,
        15_000,
        false,
        true,
        true,
        1,
        CutPlanOptions {
            coalesce_lane_group: 4,
            coalesce_max_steps: 48,
            hard_max_cut_steps: 48,
            max_cut_plan_bytes: 1024,
        },
    )
    .unwrap();
    assert_eq!(r_byte_abort.status, SolveStatus::Unsat);
    assert!(r_byte_abort.cut_plan.is_empty());
    assert!(r_byte_abort.cut_plan_capped);
    assert!(!r_byte_abort.cuts.is_empty());

    // 3. JSON RPC `solve_smt2` roundtrip with `hard_max_cut_steps` & `max_cut_plan_bytes`.
    let q_json_escaped = Json::Str(q.clone()).to_json_string();
    let req_ok = format!(
        r#"{{"cmd":"solve_smt2","smt2":{q_json_escaped},"timeout_ms":15000,"produce_model":false,"fraig":true,"emit_cuts":true,"max_threads":1,"coalesce_lane_group":4,"coalesce_max_steps":48,"hard_max_cut_steps":48,"max_cut_plan_bytes":524288}}"#
    );
    let j_ok = parse_json(&handle_request_json(&req_ok, None)).unwrap();
    let o_ok = j_ok.as_obj().unwrap();
    assert_eq!(o_ok.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(o_ok.get("status"), Some(&Json::Str("unsat".to_string())));
    assert_eq!(o_ok.get("cut_plan_capped"), Some(&Json::Bool(true)));
    let j_plan = o_ok.get("cut_plan").unwrap().as_array().unwrap();
    assert!(j_plan.len() >= 2 && j_plan.len() <= 48);

    let req_abort = format!(
        r#"{{"cmd":"solve_smt2","smt2":{q_json_escaped},"timeout_ms":15000,"produce_model":false,"fraig":true,"emit_cuts":true,"max_threads":1,"hard_max_cut_steps":48,"max_cut_plan_bytes":512}}"#
    );
    let j_ab = parse_json(&handle_request_json(&req_abort, None)).unwrap();
    let o_ab = j_ab.as_obj().unwrap();
    assert_eq!(o_ab.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(o_ab.get("status"), Some(&Json::Str("unsat".to_string())));
    assert_eq!(o_ab.get("cut_plan_capped"), Some(&Json::Bool(true)));
    assert!(o_ab.get("cut_plan").unwrap().as_array().unwrap().is_empty());

    // 4. Compact query that naturally fits inside hard_max_cut_steps=48 -> NOT capped (`false`).
    let q_small = build_deep_multistage_blend_smt2(4, 4);
    let q_small_esc = Json::Str(q_small).to_json_string();
    let req_small = format!(
        r#"{{"cmd":"solve_smt2","smt2":{q_small_esc},"timeout_ms":5000,"produce_model":false,"fraig":true,"emit_cuts":true,"max_threads":1,"coalesce_lane_group":4,"coalesce_max_steps":48,"hard_max_cut_steps":48,"max_cut_plan_bytes":524288}}"#
    );
    let j_sm = parse_json(&handle_request_json(&req_small, None)).unwrap();
    let o_sm = j_sm.as_obj().unwrap();
    assert_eq!(o_sm.get("status"), Some(&Json::Str("unsat".to_string())));
    assert_eq!(o_sm.get("cut_plan_capped"), Some(&Json::Bool(false)));
    let sm_plan = o_sm.get("cut_plan").unwrap().as_array().unwrap();
    assert!(sm_plan.len() >= 2 && sm_plan.len() <= 48);
}

#[test]
fn guard_focus_keeps_large_arithmetic_base_and_feasibility() {
    use pare_bv_sat::smt2_parser::abduce_interval_guard;
    let mut base = "(declare-const x (_ BitVec 32))".to_owned();
    for i in 0..8 {
        base.push_str(&format!(
            "(declare-const a{i} (_ BitVec 64))(declare-const b{i} (_ BitVec 64))
             (declare-const c{i} (_ BitVec 64))(assert (= (bvadd a{i} b{i}) c{i}))"
        ));
    }
    base.push_str("(assert (= x ((_ extract 31 0) c0)))");
    let bad = "(= x #x00000000)";
    let r = abduce_interval_guard(&base, bad, "x", "nonzero", 5000).unwrap();
    assert_eq!(r.status, "proved");
    assert!(r.exact && r.non_vacuous);
    base.push_str("(assert (= a0 (bvneg b0)))");
    let r = abduce_interval_guard(&base, bad, "x", "nonzero", 5000).unwrap();
    assert_eq!(r.status, "unsatisfiable");
    assert!(!r.non_vacuous);
}

#[test]
fn wide_induction_rechecks_earlier_groups_after_a_late_counterexample() {
    use pare_bv_sat::smt2_parser::{AbduceInvariantRequest, PhiVar, abduce_invariant};
    // The last predicate is lost at 0 -> 1. The first group initially
    // follows from that predicate, but must be retested at 1 -> 2.
    let mut req = AbduceInvariantRequest {
        phi_vars: vec![PhiVar { name: "i".into(), next_name: "j".into(), width: 32 }],
        init_smt2: "(= i #x00000000)".into(),
        step_smt2: "(= j (bvadd i #x00000001))".into(),
        exit_smt2: "(bvuge i #x00000002)".into(),
        bad_smt2: "(bvugt i #x00000002)".into(),
        candidate_preds: vec![
            "(bvule i #x00000001)".into(),
            "(bvule i #x00000002)".into(),
            "(= i #x00000000)".into(),
        ],
        timeout_ms: 5000,
        ..Default::default()
    };
    let r = abduce_invariant(&req).unwrap();
    assert_eq!(r.status, "proved");
    assert!(r.rounds >= 3);
    assert!(!r.predicates.contains(&req.candidate_preds[0]));
    assert!(r.predicates.contains(&req.candidate_preds[1]));
    assert!(!r.predicates.contains(&req.candidate_preds[2]));
    req.bad_smt2 = "(= i #x00000002)".into();
    assert_eq!(abduce_invariant(&req).unwrap().status, "failed");
}
