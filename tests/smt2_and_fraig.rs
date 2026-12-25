//! Comprehensive tests for:
//! - Strict SMT-LIB2 QF_BV shift (`bvshl`, `bvlshr`, `bvashr`) & signed div/rem (`bvsdiv`, `bvsrem`)
//! - Arbitrary widths (`1, 8, 16, 32, 64, 128, 256, 512`) and >64-bit decimal/hex/bin constants
//! - Pare `pare_x86_core/solver.py` flat SSA `define-fun` + `|quoted|` format
//! - GF(2) linear XOR-cone canonicalization (CRC / SIMD parity trees)
//! - FRAIG SAT-sweeping soundness & speedup on multi-lane SIMD miters
//! - Wall-clock `timeout_ms` enforcement & graceful `QF_ABV` array rejection

use pare_bv_sat::sat::SolveStatus;
use pare_bv_sat::smt2_parser::{ModelVal, solve_smt2};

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

    let q_arr = r#"
(set-logic QF_ABV)
(declare-fun |mem| () (Array (_ BitVec 64) (_ BitVec 8)))
(assert (= (select |mem| (_ bv0 64)) (_ bv1 8)))
(check-sat)
"#;
    let res = solve_smt2(q_arr, 5000, false, true).unwrap();
    assert_eq!(res.status, SolveStatus::Unknown);
    assert!(res.reason.is_some());
}

#[test]
fn smt2_respects_wall_clock_timeout() {
    // Hard 32-bit general symbolic division identity that won't finish in 50ms -> must return Unknown promptly!
    let hard = r#"
(set-logic QF_BV)
(declare-const a (_ BitVec 32))
(declare-const b (_ BitVec 32))
(assert (bvugt b (_ bv0 32)))
(assert (distinct (bvadd (bvmul (bvudiv a b) b) (bvurem a b)) a))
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
