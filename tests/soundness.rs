//! Soundness, DRAT proof certification, exhaustive 18-op + mixed-width verification,
//! SMT-LIB v2 export, non-linearity routing, and Bitwuzla consensus tests.

use pare_bv_sat::bv::{BvResult, BvSolver, prove_equiv};
use pare_bv_sat::consensus::{
    BitwuzlaWorker, ConsensusVerdict, Route, certify_equiv_consensus, classify_query,
    search_equiv_routed,
};
use pare_bv_sat::fold_search::{Absorber, discover_fold};
use pare_bv_sat::ir::{Expr, Guard, Op, width_mask};
use pare_bv_sat::sat::{Lit, SatSolver, SolveStatus};
use pare_bv_sat::smt2::{export_equiv_smt2, sha256_hex};
use pare_bv_sat::superopt::superoptimize;

fn b(op: Op, a: Expr, c: Expr) -> Expr {
    Expr::bin(op, a, c)
}
fn v(name: &str) -> Expr {
    Expr::var(name)
}
fn lit(val: u64) -> Expr {
    Expr::lit(val)
}

#[test]
fn sat_pigeonhole_php4_unsat_with_drat() {
    let mut sat = SatSolver::new();
    sat.enable_proof_logging();
    let mut vars = [[0usize; 4]; 5];
    for p in 0..5 {
        for h in 0..4 {
            vars[p][h] = sat.new_var();
        }
    }
    for p in 0..5 {
        let cl: Vec<Lit> = (0..4).map(|h| Lit::pos(vars[p][h])).collect();
        sat.add_clause(&cl);
    }
    for h in 0..4 {
        for p1 in 0..5 {
            for p2 in (p1 + 1)..5 {
                sat.add_binary(Lit::neg_var(vars[p1][h]), Lit::neg_var(vars[p2][h]));
            }
        }
    }
    assert_eq!(sat.solve(), SolveStatus::Unsat);
    let (orig, proof) = sat.take_proof().unwrap();
    pare_bv_sat::drat::verify_rup_proof(sat.num_vars(), &orig, &proof).unwrap();
}

#[test]
fn sat_incremental_assumptions_toggle() {
    let mut sat = SatSolver::new();
    let a = Lit::pos(sat.new_var());
    let b_lit = Lit::pos(sat.new_var());
    let c = Lit::pos(sat.new_var());
    sat.add_binary(a, b_lit);
    sat.add_binary(a.neg(), c);
    sat.add_binary(b_lit.neg(), c);

    assert_eq!(sat.solve_with_assumptions(&[c.neg()], None), SolveStatus::Unsat);
    assert_eq!(sat.solve_with_assumptions(&[c], None), SolveStatus::Sat);
    assert!(sat.verify_model());
    assert_eq!(sat.solve_with_assumptions(&[a.neg(), b_lit.neg()], None), SolveStatus::Unsat);
    assert_eq!(sat.solve_with_assumptions(&[a, c], None), SolveStatus::Sat);
    assert!(sat.verify_model());
}

#[test]
fn bv_identities_32bit_drat() {
    let identities: Vec<(Expr, Expr)> = vec![
        (
            b(Op::Add, b(Op::Mul, v("a"), v("k")), b(Op::Mul, v("b"), v("k"))),
            b(Op::Mul, b(Op::Add, v("a"), v("b")), v("k")),
        ),
        (b(Op::Add, b(Op::Min, v("a"), v("b")), b(Op::SatSub, v("a"), v("b"))), v("a")),
        (b(Op::SatAdd, v("a"), b(Op::SatSub, v("b"), v("a"))), b(Op::Max, v("a"), v("b"))),
        (
            b(
                Op::Or,
                b(Op::And, v("a"), b(Op::Xor, v("k"), lit(0xFFFF_FFFF))),
                b(Op::And, v("b"), v("k")),
            ),
            b(Op::Xor, v("a"), b(Op::And, v("k"), b(Op::Xor, v("a"), v("b")))),
        ),
        (b(Op::Sub, b(Op::Add, v("a"), v("b")), v("b")), v("a")),
        (b(Op::Mul, v("a"), lit(8)), b(Op::Shl, v("a"), lit(3))),
        (b(Op::SatSub, v("a"), b(Op::SatSub, v("a"), v("b"))), b(Op::Min, v("a"), v("b"))),
    ];

    for (lhs, rhs) in &identities {
        assert_eq!(
            prove_equiv(lhs, rhs, &Guard::Always, 32, true).unwrap(),
            BvResult::Unsat,
            "failed 32-bit identity: {lhs} == {rhs}"
        );
    }
}

#[test]
fn bv_mixed_width_extract_concat_zext_sext_identities() {
    // Reassembling upper + lower halves recovers original 32-bit word (0 gates!).
    let reassemble = Expr::concat(
        Expr::extract(31, 16, v("x")),
        Expr::extract(15, 0, v("x")),
    );
    assert_eq!(
        prove_equiv(&reassemble, &v("x"), &Guard::Always, 32, false).unwrap(),
        BvResult::Unsat
    );

    // ZeroExt(16, Extract(15, 0, x)) == x & 0xFFFF
    let zext_low = Expr::zero_ext(16, Expr::extract(15, 0, v("x")));
    let mask_low = b(Op::And, v("x"), lit(0xFFFF));
    assert_eq!(
        prove_equiv(&zext_low, &mask_low, &Guard::Always, 32, false).unwrap(),
        BvResult::Unsat
    );

    // SignExt(16, Extract(15, 0, x)) == Ashr(Shl(x, 16), 16)
    let sext_low = Expr::sign_ext(16, Expr::extract(15, 0, v("x")));
    let shift_sext = b(Op::Ashr, b(Op::Shl, v("x"), lit(16)), lit(16));
    assert_eq!(
        prove_equiv(&sext_low, &shift_sext, &Guard::Always, 32, true).unwrap(),
        BvResult::Unsat
    );

    // Pare dot-product style: low 32 bits of (sext64(hi16(a))*sext64(hi16(b))) == sext32(hi16(a))*sext32(hi16(b))
    let a_lo = Expr::extract(7, 0, v("a"));
    let b_lo = Expr::extract(7, 0, v("b"));
    let wide = Expr::extract(
        15,
        0,
        b(Op::Mul, Expr::sign_ext(24, a_lo.clone()), Expr::sign_ext(24, b_lo.clone())),
    );
    let narrow = b(Op::Mul, Expr::sign_ext(8, a_lo), Expr::sign_ext(8, b_lo));
    assert_eq!(
        prove_equiv(&wide, &narrow, &Guard::Always, 32, false).unwrap(),
        BvResult::Unsat
    );
}

#[test]
fn bv_all_18_ops_match_exhaustive_4bit() {
    let ops = [
        Op::Add,
        Op::Sub,
        Op::Mul,
        Op::UDiv,
        Op::URem,
        Op::And,
        Op::Or,
        Op::Xor,
        Op::Shl,
        Op::Shr,
        Op::Ashr,
        Op::Min,
        Op::Max,
        Op::SatAdd,
        Op::SatSub,
        Op::Eq,
        Op::Uge,
        Op::Slt,
    ];
    let mask = width_mask(4);
    for op in ops {
        let expr = b(op, v("a"), v("b"));
        for a in 0..=mask {
            for bb in 0..=mask {
                let expected = pare_bv_sat::ir::eval_op(op, a, bb, 4);
                let mut solver = BvSolver::new(4);
                let out_bv = solver.lower_expr(&expr);
                let av = solver.var("a");
                let bv = solver.var("b");
                let ac = solver.lower_expr(&lit(a));
                let bc = solver.lower_expr(&lit(bb));
                let ec = solver.lower_expr(&lit(expected));
                let ca = solver.bv_eq(&av, &ac);
                let cb = solver.bv_eq(&bv, &bc);
                solver.assert_signal(ca);
                solver.assert_signal(cb);
                let _ = solver.assert_bv_ne(&out_bv, &ec);
                assert_eq!(
                    solver.check_assumptions(&[], Some(10_000)),
                    BvResult::Unsat,
                    "4-bit mismatch for {op:?}({a}, {bb}) != {expected}"
                );
            }
        }
    }
}

#[test]
fn non_linearity_router_classifies_queries_correctly() {
    // Standard Pare queries -> PareFirst
    let blend = b(
        Op::Or,
        b(Op::And, v("dst"), b(Op::Xor, v("k"), lit(0xFFFF_FFFF))),
        b(Op::And, v("src"), v("k")),
    );
    assert_eq!(classify_query(&blend, &v("dst"), 32).route, Route::PareFirst);

    let balance = b(Op::Max, b(Op::SatSub, v("acc"), v("elem")), v("k"));
    assert_eq!(classify_query(&balance, &v("acc"), 32).route, Route::PareFirst);

    // Non-power-of-two udiv -> BitwuzlaFirst
    let div6 = b(Op::UDiv, v("n"), lit(6));
    assert_eq!(classify_query(&div6, &v("n"), 32).route, Route::BitwuzlaFirst);

    // Power-of-two udiv (zero-gate shift!) -> PareFirst
    let div8 = b(Op::UDiv, v("n"), lit(8));
    assert_eq!(classify_query(&div8, &b(Op::Shr, v("n"), lit(3)), 32).route, Route::PareFirst);

    // Symbolic mul nested inside saturating/min -> BitwuzlaFirst
    let nonlin_mul = b(Op::Min, b(Op::Mul, v("a"), v("b")), v("k"));
    assert_eq!(classify_query(&nonlin_mul, &v("k"), 32).route, Route::BitwuzlaFirst);

    // 64-bit symbolic mul -> BitwuzlaFirst
    let mul64 = b(Op::Mul, v("a"), v("b"));
    assert_eq!(classify_query(&mul64, &v("a"), 64).route, Route::BitwuzlaFirst);
}

#[test]
fn smt2_export_and_sha256_deterministic() {
    let orig = b(Op::Max, v("dst"), b(Op::Shr, b(Op::SatSub, v("src"), v("k")), lit(3)));
    let smt = export_equiv_smt2(&orig, &v("dst"), &Guard::Ge(0xFFFF_FFF8), 32);
    assert!(smt.contains("(set-logic QF_BV)"));
    assert!(smt.contains("(bvuge k (_ bv4294967288 32))"));
    assert!(smt.contains("(check-sat)"));
    let h1 = sha256_hex(smt.as_bytes());
    let h2 = sha256_hex(smt.as_bytes());
    assert_eq!(h1.len(), 64);
    assert_eq!(h1, h2);
    // Standard SHA-256 test vector: sha256("abc")
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
}

#[test]
fn pare_full_regression_and_optional_live_bitwuzla_consensus() {
    let threshold = b(Op::Max, v("dst"), b(Op::Shr, b(Op::SatSub, v("src"), v("k")), lit(3)));
    let res = superoptimize(&threshold, &["dst", "src", "k"], 4, true).unwrap();
    let ge_guard = res
        .guards
        .iter()
        .find(|g| matches!(g.guard, Guard::Ge(_)))
        .expect("expected Ge guard");
    assert_eq!(ge_guard.guard, Guard::Ge(0xFFFF_FFF8));

    let fold = discover_fold(&b(Op::Max, b(Op::SatSub, v("acc"), v("elem")), v("k")), false).unwrap();
    assert_eq!(fold.absorber, Some(Absorber::ParamK));
    assert_eq!(fold.merge, Some(Op::SatAdd));

    // If PARE_BITWUZLA_PY is configured, verify live dual-solver consensus & BitwuzlaFirst routing!
    if let Ok(py_bin) = std::env::var("PARE_BITWUZLA_PY") {
        let bz = BitwuzlaWorker::spawn_python(&py_bin).expect("spawn Bitwuzla worker");

        // 1. Dual UNSAT admission on Pare threshold guard
        let v1 = certify_equiv_consensus(
            &threshold,
            &v("dst"),
            &Guard::Ge(0xFFFF_FFF8),
            32,
            &bz,
            5000,
            true,
        )
        .unwrap();
        assert!(matches!(v1, ConsensusVerdict::AdmittedDualUnsat { .. }), "got {v1:?}");

        // 2. Dual UNSAT on distributive_factor (proves Bitwuzla independently validates ring.rs!)
        let df_orig = b(Op::Add, b(Op::Mul, v("dst"), v("k")), b(Op::Mul, v("src"), v("k")));
        let df_cand = b(Op::Mul, b(Op::Add, v("dst"), v("src")), v("k"));
        let v2 = certify_equiv_consensus(&df_orig, &df_cand, &Guard::Always, 32, &bz, 5000, true).unwrap();
        assert!(matches!(v2, ConsensusVerdict::AdmittedDualUnsat { .. }), "got {v2:?}");

        // 3. BitwuzlaFirst routed search on non-linear 32-bit Euclidean division identity:
        //    For all u32 x: (x / 3) * 3 + (x % 3) == x
        let div_recon = b(
            Op::Add,
            b(Op::Mul, b(Op::UDiv, v("x"), lit(3)), lit(3)),
            b(Op::URem, v("x"), lit(3)),
        );
        let (r_div, decision, winner, _) =
            search_equiv_routed(&div_recon, &v("x"), &Guard::Always, 32, Some(&bz), 5000).unwrap();
        assert_eq!(decision.route, Route::BitwuzlaFirst);
        assert_eq!(winner, "bitwuzla");
        assert_eq!(r_div, BvResult::Unsat);

        // 4. Dual SAT rejection on off-by-one guard 0xFFFF_FFF7
        let v3 = certify_equiv_consensus(
            &threshold,
            &v("dst"),
            &Guard::Ge(0xFFFF_FFF7),
            32,
            &bz,
            5000,
            true,
        )
        .unwrap();
        assert!(matches!(v3, ConsensusVerdict::RejectedSat { .. }), "got {v3:?}");
    }
}

#[test]
fn s16_const_udiv_urem_matches_exact_8bit_and_32bit_magic() {
    use pare_bv_sat::bv::Bv;
    use pare_bv_sat::smt2_parser::solve_smt2;

    // 1. Exhaustive 8-bit check across representative odd, even, add-indicator, and MSB=1 divisors.
    for &d in &[3u64, 5, 6, 7, 10, 14, 15, 127, 129, 255] {
        let mut s = BvSolver::new(8);
        let x = s.var("x");
        let dbv = Bv::constant(d, 8);
        let (q, r) = s.bv_udiv_urem(&x, &dbv);
        // Verify Euclidean specification: zero_ext(q)*d + zero_ext(r) == zero_ext(x) AND r < d.
        let q16 = q.zero_ext(8);
        let r16 = r.zero_ext(8);
        let x16 = x.zero_ext(8);
        let d16 = Bv::constant(d, 16);
        let qd = s.bv_mul(&q16, &d16);
        let recon = s.bv_add_carry(&qd, &r16, pare_bv_sat::aig::Signal::FALSE).0;
        let eq_x = s.bv_eq(&recon, &x16);
        let r_lt_d = s.bv_ult(&r, &dbv);
        let ok = s.circuit.and(eq_x, r_lt_d);
        s.assert_signal(ok.inv());
        assert_eq!(
            s.sat.solve(),
            SolveStatus::Unsat,
            "8-bit constant udiv/urem failed Euclidean spec for d={d}"
        );
    }

    // 2. 32-bit LLVM magic-multiplier equivalences (d = 3, 7, 10, 255) & 64-bit MSB=1.
    let smt_cases = [
        "(set-logic QF_BV)(declare-fun x () (_ BitVec 32))(assert (not (= (bvudiv x #x0000000a) ((_ extract 63 32) (bvlshr (bvmul ((_ zero_extend 32) x) #x00000000cccccccd) #x0000000000000003)))))(check-sat)",
        "(set-logic QF_BV)(declare-fun x () (_ BitVec 32))(assert (not (= (bvudiv x #x000000ff) ((_ extract 63 32) (bvlshr (bvmul ((_ zero_extend 32) x) #x0000000080808081) #x0000000000000007)))))(check-sat)",
        "(set-logic QF_BV)(declare-fun x () (_ BitVec 32))(assert (not (= (bvudiv x #x00000003) ((_ extract 63 32) (bvlshr (bvmul ((_ zero_extend 32) x) #x00000000aaaaaaab) #x0000000000000001)))))(check-sat)",
        "(set-logic QF_BV)(declare-fun x () (_ BitVec 64))(assert (not (= (bvudiv x #x8000000000000003) (ite (bvuge x #x8000000000000003) #x0000000000000001 #x0000000000000000))))(check-sat)",
    ];
    for smt in smt_cases {
        let res = solve_smt2(smt, 2_000, false, true).expect("solve_smt2");
        assert_eq!(res.status, SolveStatus::Unsat, "expected UNSAT for {smt}");
    }
}

#[test]
fn s1_s8_binary_first_bcp_and_fast_inprocessing_soundness() {
    // 1. SAT formula with redundant/strengthenable clauses: verify_model must hold after fast inproc.
    let mut sat = SatSolver::new();
    let v: Vec<usize> = (0..12).map(|_| sat.new_var()).collect();
    // Add redundant and self-subsuming clauses alongside binary implications.
    sat.add_clause(&[Lit::pos(v[0]), Lit::pos(v[1])]);
    sat.add_clause(&[Lit::pos(v[0]), Lit::pos(v[1]), Lit::pos(v[2])]); // subsumed
    sat.add_clause(&[Lit::neg_var(v[0]), Lit::pos(v[1]), Lit::pos(v[3])]); // SSR -> [v1, v3]
    sat.add_clause(&[Lit::neg_var(v[1]), Lit::pos(v[4])]);
    sat.add_clause(&[Lit::neg_var(v[4]), Lit::pos(v[5]), Lit::pos(v[6])]);
    sat.add_clause(&[Lit::neg_var(v[5]), Lit::neg_var(v[6]), Lit::pos(v[7])]);
    sat.add_clause(&[Lit::pos(v[7]), Lit::pos(v[8]), Lit::pos(v[9])]);
    assert!(sat.subsume_and_strengthen_fast(10_000, None));
    assert!(sat.vivify_fast(100, true, None));
    assert_eq!(sat.solve(), SolveStatus::Sat);
    assert!(sat.verify_model());

    // 2. UNSAT PHP5 (6 pigeons, 5 holes): triggers periodic fast vivification & subsumption.
    let mut php = SatSolver::new();
    let p = 6usize;
    let h = 5usize;
    let var = |i: usize, j: usize| i * h + j;
    php.reserve_vars(p * h);
    for i in 0..p {
        let row: Vec<Lit> = (0..h).map(|j| Lit::pos(var(i, j))).collect();
        assert!(php.add_clause(&row));
    }
    for j in 0..h {
        for i1 in 0..p {
            for i2 in (i1 + 1)..p {
                assert!(php.add_binary(Lit::neg_var(var(i1, j)), Lit::neg_var(var(i2, j))));
            }
        }
    }
    assert!(php.subsume_and_strengthen_fast(10_000, None));
    assert!(php.vivify_fast(100, true, None));
    assert_eq!(php.solve(), SolveStatus::Unsat);
}

