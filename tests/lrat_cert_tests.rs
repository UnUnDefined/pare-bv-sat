//! Comprehensive tests for `EVIS-CERT-v1` canonical bit-blasting & native binary `LRAT` proofs.

use pare_bv_sat::bindag::*;
use pare_bv_sat::bv_cert::{CertOutcome, solve_evbd_certified};
use pare_bv_sat::json_cli::{Json, handle_request_json, parse_json};
use pare_bv_sat::lrat::{CERT_HEADER_SIZE, CERT_MAGIC, DEFAULT_CERT_MAX_BYTES, sha256_bytes};
use pare_bv_sat::sat::{Lit, ProveClauseOutcome, SatSolver, SolveStatus};
use pare_bv_sat::smt2_parser::{CutPlanOptions, ModelVal};

/// Tiny test-only binary LRAT checker (checks direct SatSolver LRAT output on raw CNF formulas).
fn check_raw_lrat(num_vars: u32, orig: &[Vec<Lit>], cert: &[u8]) -> Result<(), String> {
    if cert.len() < CERT_HEADER_SIZE || &cert[0..8] != CERT_MAGIC {
        return Err("bad header".into());
    }
    let hdr_vars = u32::from_le_bytes(cert[12..16].try_into().unwrap());
    let hdr_orig = u64::from_le_bytes(cert[16..24].try_into().unwrap());
    let hdr_steps = u64::from_le_bytes(cert[24..32].try_into().unwrap());
    if hdr_vars != num_vars || hdr_orig != orig.len() as u64 {
        return Err(format!("header mismatch: ({hdr_vars},{hdr_orig}) vs ({num_vars},{})", orig.len()));
    }

    let mut live: std::collections::HashMap<u64, Vec<i32>> = std::collections::HashMap::new();
    for (i, cl) in orig.iter().enumerate() {
        let dl: Vec<i32> = cl
            .iter()
            .map(|&l| {
                let v = (l.var() + 1) as i32;
                if l.is_neg() { -v } else { v }
            })
            .collect();
        live.insert((i as u64) + 1, dl);
    }

    let mut pos = CERT_HEADER_SIZE;
    let rd_u8 = |p: &mut usize| -> Result<u8, String> {
        if *p >= cert.len() {
            return Err("eof".into());
        }
        let b = cert[*p];
        *p += 1;
        Ok(b)
    };
    let rd_leb = |p: &mut usize| -> Result<u64, String> {
        let mut val = 0u64;
        let mut sh = 0u32;
        loop {
            let b = rd_u8(p)?;
            val |= ((b & 0x7F) as u64) << sh;
            if (b & 0x80) == 0 {
                return Ok(val);
            }
            sh += 7;
        }
    };

    let mut max_id = orig.len() as u64;
    let mut assigns = vec![0i8; num_vars as usize + 1];
    let mut trail = Vec::new();
    let mut derived_empty = false;

    for step in 0..hdr_steps {
        match rd_u8(&mut pos)? {
            b'd' => loop {
                let id = rd_leb(&mut pos)?;
                if id == 0 {
                    break;
                }
                if live.remove(&id).is_none() {
                    return Err(format!("step {step}: delete missing {id}"));
                }
            },
            b'a' => {
                let id = rd_leb(&mut pos)?;
                if id <= max_id {
                    return Err(format!("step {step}: non-monotonic id {id}"));
                }
                max_id = id;
                let mut lits = Vec::new();
                loop {
                    let enc = rd_leb(&mut pos)?;
                    if enc == 0 {
                        break;
                    }
                    let v = (enc >> 1) as i32;
                    lits.push(if (enc & 1) == 0 { v } else { -v });
                }
                let mut hints = Vec::new();
                loop {
                    let h = rd_leb(&mut pos)?;
                    if h == 0 {
                        break;
                    }
                    hints.push(h);
                }

                trail.clear();
                for &l in &lits {
                    let nl = -l;
                    let v = nl.unsigned_abs() as usize;
                    assigns[v] = if nl < 0 { -1 } else { 1 };
                    trail.push(v);
                }
                let mut conflict = false;
                for (hi, &hid) in hints.iter().enumerate() {
                    let cl = live.get(&hid).ok_or_else(|| format!("step {step}: missing hint {hid}"))?;
                    let mut un = 0usize;
                    let mut unit = 0i32;
                    for &hl in cl {
                        let av = assigns[hl.unsigned_abs() as usize];
                        let lv = if hl < 0 { -av } else { av };
                        if lv == 1 {
                            return Err(format!("step {step}: hint {hid} already sat"));
                        } else if lv == 0 {
                            un += 1;
                            unit = hl;
                        }
                    }
                    if un >= 2 {
                        return Err(format!("step {step}: hint {hid} not unit ({un})"));
                    }
                    if un == 1 {
                        let v = unit.unsigned_abs() as usize;
                        assigns[v] = if unit < 0 { -1 } else { 1 };
                        trail.push(v);
                    } else {
                        conflict = true;
                        if hi + 1 != hints.len() {
                            return Err(format!("step {step}: unused trailing hints"));
                        }
                        break;
                    }
                }
                for &v in &trail {
                    assigns[v] = 0;
                }
                if !conflict {
                    return Err(format!("step {step} (id {id}): RUP failed"));
                }
                if lits.is_empty() {
                    derived_empty = true;
                }
                live.insert(id, lits);
            }
            tag => return Err(format!("unknown tag {tag}")),
        }
    }
    if pos != cert.len() {
        return Err("trailing bytes".into());
    }
    if !derived_empty {
        return Err("no empty clause".into());
    }
    Ok(())
}

/// Build Pigeonhole Principle PHP(n+1, n) CNF: guaranteed UNSAT, exercises 1-UIP, minimization,
/// restarts, clause DB reductions (`d`), and (for n=6/7) failed-literal probing!
fn build_php(holes: usize) -> (usize, Vec<Vec<Lit>>) {
    let pigeons = holes + 1;
    let num_vars = pigeons * holes;
    let var = |p: usize, h: usize| p * holes + h;
    let mut clauses = Vec::new();
    for p in 0..pigeons {
        clauses.push((0..holes).map(|h| Lit::pos(var(p, h))).collect());
    }
    for h in 0..holes {
        for p1 in 0..pigeons {
            for p2 in (p1 + 1)..pigeons {
                clauses.push(vec![Lit::neg_var(var(p1, h)), Lit::neg_var(var(p2, h))]);
            }
        }
    }
    (num_vars, clauses)
}

#[test]
fn lrat_sat_solver_php_exercises_minimization_deletions_and_probing() {
    for holes in [4usize, 5, 6] {
        let (nvars, clauses) = build_php(holes);
        let mut sat = SatSolver::new();
        for _ in 0..nvars {
            sat.new_var();
        }
        sat.enable_lrat(clauses.len() as u64, DEFAULT_CERT_MAX_BYTES);
        for (i, cl) in clauses.iter().enumerate() {
            assert!(sat.add_orig_clause_lrat((i as u64) + 1, cl));
        }
        assert_eq!(sat.solve(), SolveStatus::Unsat);
        let lrat = sat.take_lrat().unwrap();
        assert!(lrat.derived_empty);
        let cert = lrat.finish_cert([0xAB; 32]).unwrap();
        check_raw_lrat(nvars as u32, &clauses, &cert)
            .unwrap_or_else(|e| panic!("PHP({},{holes}) LRAT check failed: {e}", holes + 1));
    }
}

#[test]
fn lrat_trivial_and_level0_unsat_cases() {
    // 1. Direct empty original clause
    let clauses = vec![vec![]];
    let mut sat = SatSolver::new();
    sat.enable_lrat(1, DEFAULT_CERT_MAX_BYTES);
    assert!(!sat.add_orig_clause_lrat(1, &[]));
    let cert = sat.take_lrat().unwrap().finish_cert([0; 32]).unwrap();
    check_raw_lrat(0, &clauses, &cert).unwrap();

    // 2. Unit propagation chain at level 0: [x0], [!x0, x1], [!x1, x2], [!x0, !x2]
    let clauses = vec![
        vec![Lit::pos(0)],
        vec![Lit::neg_var(0), Lit::pos(1)],
        vec![Lit::neg_var(1), Lit::pos(2)],
        vec![Lit::neg_var(0), Lit::neg_var(2)],
    ];
    let mut sat = SatSolver::new();
    for _ in 0..3 {
        sat.new_var();
    }
    sat.enable_lrat(clauses.len() as u64, DEFAULT_CERT_MAX_BYTES);
    let mut ok = true;
    for (i, cl) in clauses.iter().enumerate() {
        if !sat.add_orig_clause_lrat((i as u64) + 1, cl) {
            ok = false;
            break;
        }
    }
    assert!(!ok);
    let cert = sat.take_lrat().unwrap().finish_cert([1; 32]).unwrap();
    check_raw_lrat(3, &clauses, &cert).unwrap();
}

#[test]
fn certified_evbd_covers_core_qfbv_ops_and_identities() {
    // 1. Hacker's Delight carry-free add identity: (x ^ y) + ((x & y) << 1) == x + y (16-bit)
    let mut b = EvbdBuilder::new();
    let x = b.sym_bv("x", 16);
    let y = b.sym_bv("y", 16);
    let c1 = b.bv_u64(1, 16);
    let xor = b.binary(OP_BXOR, SORT_BV, 16, x, y);
    let and = b.binary(OP_BAND, SORT_BV, 16, x, y);
    let shl = b.binary(OP_BSHL, SORT_BV, 16, and, c1);
    let lhs = b.binary(OP_BADD, SORT_BV, 16, xor, shl);
    let rhs = b.binary(OP_BADD, SORT_BV, 16, x, y);
    let ne = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, rhs);
    let slab = b.finish(&[ne]);

    let res = solve_evbd_certified(&slab, 10_000, false, false, false, 1, CutPlanOptions::default(), DEFAULT_CERT_MAX_BYTES).unwrap();
    assert_eq!(res.solve.status, SolveStatus::Unsat);
    match res.cert {
        CertOutcome::Certified(art) => {
            assert_eq!(&art.bytes[0..8], CERT_MAGIC);
            assert_eq!(&art.bytes[32..64], &sha256_bytes(&slab));
            assert!(art.num_steps >= 1);
        }
        other => panic!("expected Certified, got {other:?}"),
    }

    // 2. Signed/unsigned division & remainder identity: (b != 0) => (b * (a /u b) + (a %u b) == a) (8-bit)
    let mut b = EvbdBuilder::new();
    let a = b.sym_bv("a", 8);
    let d = b.sym_bv("d", 8);
    let z = b.bv_u64(0, 8);
    let d_nz = b.binary(OP_DISTINCT, SORT_BOOL, 1, d, z);
    let q = b.binary(OP_BUDIV, SORT_BV, 8, a, d);
    let r = b.binary(OP_BUREM, SORT_BV, 8, a, d);
    let prod = b.binary(OP_BMUL, SORT_BV, 8, d, q);
    let recon = b.binary(OP_BADD, SORT_BV, 8, prod, r);
    let ne = b.binary(OP_DISTINCT, SORT_BOOL, 1, recon, a);
    let slab = b.finish(&[d_nz, ne]);

    let res = solve_evbd_certified(&slab, 10_000, false, false, false, 1, CutPlanOptions::default(), DEFAULT_CERT_MAX_BYTES).unwrap();
    assert_eq!(res.solve.status, SolveStatus::Unsat);
    assert!(matches!(res.cert, CertOutcome::Certified(_)));

    // 3. Signed comparison & shift & rotate & extract/concat/ext identity (8-bit)
    let mut b = EvbdBuilder::new();
    let x = b.sym_bv("x", 8);
    let y = b.sym_bv("y", 8);
    let slt = b.binary(OP_SLT, SORT_BOOL, 1, x, y);
    let sge = b.binary(OP_SGEQ, SORT_BOOL, 1, x, y);
    let both = b.binary(OP_AND, SORT_BOOL, 1, slt, sge);
    let slab = b.finish(&[both]);
    let res = solve_evbd_certified(&slab, 10_000, false, false, false, 1, CutPlanOptions::default(), DEFAULT_CERT_MAX_BYTES).unwrap();
    assert_eq!(res.solve.status, SolveStatus::Unsat);
    assert!(matches!(res.cert, CertOutcome::Certified(_)));
}

#[test]
fn certified_evbd_sat_models_budget_and_unsupported_fallback() {
    // 1. SAT query returns exact model and NotApplicable (NEVER emits cert!)
    let mut b = EvbdBuilder::new();
    let x = b.sym_bv("x", 32);
    let dead = b.sym_bv("unused_sym", 16);
    let _ = dead;
    let c7 = b.bv_u64(7, 32);
    let c49 = b.bv_u64(49, 32);
    let prod = b.binary(OP_BMUL, SORT_BV, 32, x, c7);
    let eq = b.binary(OP_EQ, SORT_BOOL, 1, prod, c49);
    let p = b.sym_bool("flag");
    let slab = b.finish(&[eq, p]);

    let res = solve_evbd_certified(&slab, 10_000, true, false, false, 1, CutPlanOptions::default(), DEFAULT_CERT_MAX_BYTES).unwrap();
    assert_eq!(res.solve.status, SolveStatus::Sat);
    assert!(matches!(res.cert, CertOutcome::NotApplicable));
    assert_eq!(res.solve.model.get("flag"), Some(&ModelVal::Bool(true)));
    assert!(res.solve.model.contains_key("unused_sym"));
    let x_hex = match res.solve.model.get("x") {
        Some(ModelVal::BvHex(h)) => u32::from_str_radix(h.trim_start_matches("0x"), 16).unwrap(),
        other => panic!("unexpected x model: {other:?}"),
    };
    assert_eq!(x_hex.wrapping_mul(7), 49);

    // 2. Budget exceeded returns Unsat + BudgetExceeded (NO partial cert!)
    let mut b2 = EvbdBuilder::new();
    let x = b2.sym_bv("x", 16);
    let y = b2.sym_bv("y", 16);
    let a1 = b2.binary(OP_BADD, SORT_BV, 16, x, y);
    let a2 = b2.binary(OP_BADD, SORT_BV, 16, y, x);
    let ne = b2.binary(OP_DISTINCT, SORT_BOOL, 1, a1, a2);
    let slab2 = b2.finish(&[ne]);
    let res2 = solve_evbd_certified(&slab2, 10_000, false, false, false, 1, CutPlanOptions::default(), 32).unwrap();
    assert_eq!(res2.solve.status, SolveStatus::Unsat);
    assert!(matches!(res2.cert, CertOutcome::BudgetExceeded(_)));

    // 3. Array (QF_ABV) falls back cleanly to standard solver + CertOutcome::Unsupported
    let mut b3 = EvbdBuilder::new();
    let arr = b3.sym_array("mem", 8, 8);
    let idx = b3.bv_u64(3, 8);
    let val = b3.bv_u64(42, 8);
    let st = b3.nary(OP_STORE, SORT_ARRAY, 8, 8, &[arr, idx, val]);
    let sel = b3.binary(OP_SELECT, SORT_BV, 8, st, idx);
    let ne = b3.binary(OP_DISTINCT, SORT_BOOL, 1, sel, val);
    let slab3 = b3.finish(&[ne]);
    let res3 = solve_evbd_certified(&slab3, 10_000, false, true, false, 1, CutPlanOptions::default(), DEFAULT_CERT_MAX_BYTES).unwrap();
    assert_eq!(res3.solve.status, SolveStatus::Unsat);
    assert!(matches!(res3.cert, CertOutcome::Unsupported(_)));
}

#[test]
fn json_cli_ping_and_solve_bindag_emit_cert_contract() {
    // 1. ping advertises lrat_cert_v1: true
    let pong = parse_json(&handle_request_json(r#"{"cmd":"ping"}"#, None)).unwrap();
    let pobj = pong.as_obj().unwrap();
    assert_eq!(pobj.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(pobj.get("evbd_v1"), Some(&Json::Bool(true)));
    assert_eq!(pobj.get("lrat_cert_v1"), Some(&Json::Bool(true)));

    // 2. solve_bindag emit_cert=false omits cert fields; emit_cert=true returns certified EVIS-CERT-v1
    let mut b = EvbdBuilder::new();
    let x = b.sym_bv("x", 8);
    let y = b.sym_bv("y", 8);
    let s1 = b.binary(OP_BADD, SORT_BV, 8, x, y);
    let s2 = b.binary(OP_BADD, SORT_BV, 8, y, x);
    let ne = b.binary(OP_DISTINCT, SORT_BOOL, 1, s1, s2);
    let slab = b.finish(&[ne]);
    let b64 = encode_base64(&slab);

    let req_off = format!(r#"{{"cmd":"solve_bindag","evbd_b64":"{b64}","emit_cert":false}}"#);
    let resp_off = parse_json(&handle_request_json(&req_off, None)).unwrap();
    let o_off = resp_off.as_obj().unwrap();
    assert_eq!(o_off.get("status"), Some(&Json::Str("unsat".into())));
    assert!(!o_off.contains_key("cert_status"));
    assert!(!o_off.contains_key("cert_b64"));

    let req_on = format!(r#"{{"cmd":"solve_bindag","evbd_b64":"{b64}","emit_cert":true}}"#);
    let resp_on = parse_json(&handle_request_json(&req_on, None)).unwrap();
    let o_on = resp_on.as_obj().unwrap();
    assert_eq!(o_on.get("status"), Some(&Json::Str("unsat".into())));
    assert_eq!(o_on.get("cert_status"), Some(&Json::Str("certified".into())));
    assert_eq!(o_on.get("cert_format"), Some(&Json::Str("EVIS-CERT-v1".into())));
    let cert_bytes = decode_base64(o_on.get("cert_b64").unwrap().as_str().unwrap()).unwrap();
    assert_eq!(cert_bytes.len() as i128, match o_on.get("cert_bytes").unwrap() { Json::Int(n) => *n, _ => -1 });
    assert_eq!(&cert_bytes[0..8], CERT_MAGIC);
}

#[test]
fn prove_clause_lrat_unit_binary_sat_and_budget_soundness() {
    // Build a small Tseitin circuit with two distinct encodings of `(x & y)` -> `a` and `b`,
    // plus a constant-false wire `c = x & !x`, plus an unrelated wire `d = x ^ y`.
    // Vars: 0=x, 1=y, 2=a (x & y), 3=nx (!x), 4=ny (!y), 5=or_n (nx | ny), 6=b (!or_n == x & y),
    //       7=c (x & nx == 0), 8=d (x ^ y).
    let mut orig: Vec<Vec<Lit>> = Vec::new();
    let x = Lit::pos(0);
    let y = Lit::pos(1);
    let a = Lit::pos(2);
    let nx = Lit::pos(3);
    let ny = Lit::pos(4);
    let or_n = Lit::pos(5);
    let b = Lit::pos(6);
    let c = Lit::pos(7);
    let d = Lit::pos(8);

    // a <-> x & y
    orig.push(vec![a.neg(), x]);
    orig.push(vec![a.neg(), y]);
    orig.push(vec![a, x.neg(), y.neg()]);
    // nx <-> !x, ny <-> !y
    orig.push(vec![nx.neg(), x.neg()]);
    orig.push(vec![nx, x]);
    orig.push(vec![ny.neg(), y.neg()]);
    orig.push(vec![ny, y]);
    // or_n <-> nx | ny
    orig.push(vec![or_n, nx.neg()]);
    orig.push(vec![or_n, ny.neg()]);
    orig.push(vec![or_n.neg(), nx, ny]);
    // b <-> !or_n  (De Morgan equivalent to a!)
    orig.push(vec![b.neg(), or_n.neg()]);
    orig.push(vec![b, or_n]);
    // c <-> x & nx (always false)
    orig.push(vec![c.neg(), x]);
    orig.push(vec![c.neg(), nx]);
    orig.push(vec![c, x.neg(), nx.neg()]);
    // d <-> x ^ y (not equivalent to a)
    orig.push(vec![d.neg(), x.neg(), y.neg()]);
    orig.push(vec![d.neg(), x, y]);
    orig.push(vec![d, x.neg(), y]);
    orig.push(vec![d, x, y.neg()]);
    // Root miter: a != b  (encoded via two clauses (a | b) and (!a | !b))
    orig.push(vec![a, b]);
    orig.push(vec![a.neg(), b.neg()]);

    let mut sat = SatSolver::with_capacity(9, orig.len());
    sat.reserve_vars(9);
    sat.enable_lrat(orig.len() as u64, DEFAULT_CERT_MAX_BYTES);
    for (idx, cl) in orig.iter().enumerate() {
        assert!(sat.add_orig_clause_lrat((idx as u64) + 1, cl));
    }

    // 1. Tautology -> AlreadyImplied
    assert_eq!(sat.prove_clause_lrat(&[x, x.neg()], 32, None), ProveClauseOutcome::AlreadyImplied);
    // 2. Constant wire `!c` -> Proved
    let out_c = sat.prove_clause_lrat(&[c.neg()], 32, None);
    assert!(matches!(out_c, ProveClauseOutcome::Proved | ProveClauseOutcome::AlreadyImplied));
    // 3. Binary equivalence `a -> b` (`[!a, b]`) and `b -> a` (`[a, !b]`) -> Proved or GlobalUnsat!
    let out1 = sat.prove_clause_lrat(&[a.neg(), b], 32, None);
    assert!(matches!(
        out1,
        ProveClauseOutcome::Proved | ProveClauseOutcome::AlreadyImplied | ProveClauseOutcome::GlobalUnsat
    ));
    if out1 != ProveClauseOutcome::GlobalUnsat {
        let out2 = sat.prove_clause_lrat(&[a, b.neg()], 32, None);
        assert!(matches!(
            out2,
            ProveClauseOutcome::Proved | ProveClauseOutcome::AlreadyImplied | ProveClauseOutcome::GlobalUnsat
        ));
    }
    assert_eq!(sat.solve(), SolveStatus::Unsat);

    let cert = sat.take_lrat().unwrap().into_cert([0x33u8; 32]).unwrap();
    check_raw_lrat(9, &orig, &cert).expect("prove_clause_lrat LRAT proof must verify strictly");

    // Also verify GlobalSat + reset_to_level0() on a satisfiable formula (without root miter).
    let sat_orig = &orig[..orig.len() - 2];
    let mut sat2 = SatSolver::with_capacity(9, sat_orig.len());
    sat2.reserve_vars(9);
    sat2.enable_lrat(sat_orig.len() as u64, DEFAULT_CERT_MAX_BYTES);
    for (idx, cl) in sat_orig.iter().enumerate() {
        assert!(sat2.add_orig_clause_lrat((idx as u64) + 1, cl));
    }
    // `a -> d` is FALSE when x=1, y=1 (a=1, d=0) -> GlobalSat!
    assert_eq!(sat2.prove_clause_lrat(&[a.neg(), d], 32, None), ProveClauseOutcome::GlobalSat);
    assert!(sat2.verify_model());
    sat2.reset_to_level0();
    // Solver remains clean and can still prove genuine equivalence `a <-> b`!
    assert_eq!(sat2.prove_clause_lrat(&[a.neg(), b], 32, None), ProveClauseOutcome::Proved);
    assert_eq!(sat2.prove_clause_lrat(&[a, b.neg()], 32, None), ProveClauseOutcome::Proved);
}

#[test]
fn certified_fraig_multi_stage_miter_and_mutated_sat_counterexample() {
    // Build a 4-stage 16-bit equivalence miter using two algebraically distinct encodings per stage:
    //   Stage A: carry-free add `((u ^ v) + ((u & v) << 1))` mixed with `rotate_left` + `bvmul`
    //   Stage B: direct `(u + v)` mixed with equivalent `concat(extract)` + `bvmul`
    // Multi-stage depth forces >250 CDCL conflicts on the sprint, triggering Certified FRAIG,
    // which collapses intermediate stage words via pure-RUP binary equivalence clauses!
    fn build_staged_miter(inject_bug: bool) -> Vec<u8> {
        let mut b = EvbdBuilder::new();
        let x = b.sym_bv("x", 16);
        let y = b.sym_bv("y", 16);
        let z = b.sym_bv("z", 16);
        let c1 = b.bv_u64(1, 16);
        let c_mul = b.bv_u64(0x9E37, 16);

        let mut lhs = x;
        let mut rhs = x;
        let inputs = [y, z, x, y];
        for (stage, &inp) in inputs.iter().enumerate() {
            // Left encoding: carry-free add + De Morgan OR + multiply
            let lx = b.binary(OP_BXOR, SORT_BV, 16, lhs, inp);
            let la = b.binary(OP_BAND, SORT_BV, 16, lhs, inp);
            let ls = b.binary(OP_BSHL, SORT_BV, 16, la, c1);
            let lsum = b.binary(OP_BADD, SORT_BV, 16, lx, ls);
            let lrot = b.unary(OP_ROTATE_LEFT, SORT_BV, 16, lsum, 5);
            lhs = b.binary(OP_BMUL, SORT_BV, 16, lrot, c_mul);

            // Right encoding: direct add + explicit extract/concat rotate + multiply
            let mut rsum = b.binary(OP_BADD, SORT_BV, 16, rhs, inp);
            if inject_bug && stage == 1 {
                rsum = b.binary(OP_BXOR, SORT_BV, 16, rsum, c1);
            }
            let r_lo = b.unary(OP_EXTRACT, SORT_BV, 11, rsum, (10u32 << 16) | 0);
            let r_hi = b.unary(OP_EXTRACT, SORT_BV, 5, rsum, (15u32 << 16) | 11);
            let rrot = b.binary(OP_CONCAT, SORT_BV, 16, r_lo, r_hi);
            rhs = b.binary(OP_BMUL, SORT_BV, 16, rrot, c_mul);
        }
        let ne = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, rhs);
        b.finish(&[ne])
    }

    let unsat_slab = build_staged_miter(false);
    let res = solve_evbd_certified(
        &unsat_slab,
        15_000,
        false,
        true,
        false,
        1,
        CutPlanOptions::default(),
        DEFAULT_CERT_MAX_BYTES,
    )
    .unwrap();
    assert_eq!(res.solve.status, SolveStatus::Unsat);
    assert!(
        res.solve.fraig_merges > 0,
        "expected Certified FRAIG to discover intermediate stage equivalences, got merges={}",
        res.solve.fraig_merges
    );
    match res.cert {
        CertOutcome::Certified(art) => {
            assert_eq!(&art.bytes[0..8], CERT_MAGIC);
            assert!(art.num_steps > 0);
        }
        other => panic!("expected Certified, got {other:?}"),
    }

    let sat_slab = build_staged_miter(true);
    let sat_res = solve_evbd_certified(
        &sat_slab,
        15_000,
        true,
        true,
        false,
        1,
        CutPlanOptions::default(),
        DEFAULT_CERT_MAX_BYTES,
    )
    .unwrap();
    assert_eq!(sat_res.solve.status, SolveStatus::Sat);
    assert!(matches!(sat_res.cert, CertOutcome::NotApplicable));
    assert!(sat_res.solve.model.contains_key("x"));
}

#[test]
fn lrat_backward_coi_trimming_reduces_proof_and_passes_strict_checker() {
    let (php_vars, mut clauses) = build_php(4);
    // Add an unrelated SAT gadget on fresh variables so dead lemmas can be derived and trimmed.
    let base_v = php_vars;
    let total_vars = php_vars + 4;
    let a = Lit::pos(base_v);
    let b = Lit::pos(base_v + 1);
    let c = Lit::pos(base_v + 2);
    let d = Lit::pos(base_v + 3);
    clauses.push(vec![a.neg(), b]);
    clauses.push(vec![b.neg(), c]);
    clauses.push(vec![c.neg(), d]);
    clauses.push(vec![a, d]);

    let mut sat = SatSolver::with_capacity(total_vars, clauses.len());
    sat.reserve_vars(total_vars);
    sat.enable_lrat(clauses.len() as u64, DEFAULT_CERT_MAX_BYTES);
    for (i, cl) in clauses.iter().enumerate() {
        assert!(sat.add_orig_clause_lrat((i as u64) + 1, cl));
    }
    // Derive dead lemmas on the unrelated SAT gadget before proving PHP(5,4) UNSAT.
    assert_eq!(sat.prove_clause_lrat(&[a.neg(), c], 16, None), ProveClauseOutcome::Proved);
    assert_eq!(sat.prove_clause_lrat(&[a.neg(), d], 16, None), ProveClauseOutcome::Proved);
    assert_eq!(sat.prove_clause_lrat(&[d], 16, None), ProveClauseOutcome::Proved);

    assert_eq!(sat.solve(), SolveStatus::Unsat);
    let lrat = sat.take_lrat().unwrap();
    let raw_steps = lrat.num_steps;
    let raw_bytes = lrat.body.len();
    let cert = lrat.finish_cert([0xCD; 32]).unwrap();
    let trimmed_steps = u64::from_le_bytes(cert[24..32].try_into().unwrap());
    assert!(
        trimmed_steps < raw_steps,
        "expected backward COI trimming to drop dead steps (raw={raw_steps}, trimmed={trimmed_steps})"
    );
    assert!(
        cert.len() < raw_bytes,
        "expected trimmed cert bytes ({}) < raw bytes ({raw_bytes})",
        cert.len()
    );
    check_raw_lrat(total_vars as u32, &clauses, &cert)
        .unwrap_or_else(|e| panic!("trimmed LRAT check failed: {e}"));
}

#[test]
fn lrat_certified_preprocessing_els_subsume_bve_vivify_unsat_and_sat() {
    // 1. UNSAT formula exercising:
    //    - Equivalent Literal Substitution (ELS): v0 <-> v1 <-> v2, v3 <-> !v4, v7 <-> v8
    //    - Subsumption & Self-Subsuming Resolution (SSR)
    //    - Bounded Variable Elimination (BVE)
    //    - Vivification
    //    (Uses 3-clauses for the UNSAT core so ELS performs >=4 variable replacements first!)
    let nvars = 10usize;
    let v = |i: usize| Lit::pos(i);
    let orig: Vec<Vec<Lit>> = vec![
        // ELS chains: v0 <-> v1 <-> v2, v3 <-> !v4, v7 <-> v8
        vec![v(0).neg(), v(1)],
        vec![v(1).neg(), v(0)],
        vec![v(1).neg(), v(2)],
        vec![v(2).neg(), v(1)],
        vec![v(3).neg(), v(4).neg()],
        vec![v(3), v(4)],
        vec![v(7).neg(), v(8)],
        vec![v(8).neg(), v(7)],
        // 3-CNF UNSAT core (all 8 assignments to (v2, v4, v5) blocked) + subsumed & SSR clauses:
        vec![v(2), v(4), v(5)],
        vec![v(2), v(4), v(5), v(9)],          // subsumed by [v2, v4, v5]
        vec![v(2), v(4), v(5).neg()],
        vec![v(2), v(4).neg(), v(5)],
        vec![v(2), v(4).neg(), v(5).neg()],
        vec![v(0).neg(), v(3).neg(), v(5)],    // equals [!v2, v4, v5] after ELS
        vec![v(0).neg(), v(3).neg(), v(5).neg()],
        vec![v(1).neg(), v(3), v(5), v(6)],    // resolves with next on v6 (BVE!)
        vec![v(1).neg(), v(3), v(5), v(6).neg()],
        vec![v(1).neg(), v(3), v(5).neg(), v(8)],
        vec![v(1).neg(), v(3), v(5).neg(), v(7).neg()],
    ];

    let mut sat = SatSolver::with_capacity(nvars, orig.len());
    sat.reserve_vars(nvars);
    sat.enable_lrat(orig.len() as u64, DEFAULT_CERT_MAX_BYTES);
    for (i, cl) in orig.iter().enumerate() {
        assert!(sat.add_orig_clause_lrat((i as u64) + 1, cl));
    }
    let protected = vec![false; nvars];
    let (ok_e, replaced) = sat.els_lrat(&protected, None);
    assert!(ok_e, "non-2SAT UNSAT core should remain open after ELS");
    assert!(replaced >= 4, "expected ELS to replace >=4 equiv vars, got {replaced}");
    let status = if !sat.subsume_and_strengthen_lrat(10_000, None)
        || !sat.bve_lrat(&protected, 128, None)
        || !sat.vivify_lrat(64, true, None)
    {
        SolveStatus::Unsat
    } else {
        sat.solve()
    };
    assert_eq!(status, SolveStatus::Unsat);
    let cert = sat.take_lrat().unwrap().finish_cert([0xEE; 32]).unwrap();
    check_raw_lrat(nvars as u32, &orig, &cert)
        .unwrap_or_else(|e| panic!("preprocessed UNSAT LRAT failed: {e}"));

    // 1b. Contradictory 2-SAT SCC detected directly inside `els_lrat`!
    let scc_orig: Vec<Vec<Lit>> = vec![
        vec![v(0), v(1)],
        vec![v(0), v(1).neg()],
        vec![v(0).neg(), v(1)],
        vec![v(0).neg(), v(1).neg()],
    ];
    let mut sat_scc = SatSolver::with_capacity(2, 4);
    sat_scc.reserve_vars(2);
    sat_scc.enable_lrat(4, DEFAULT_CERT_MAX_BYTES);
    for (i, cl) in scc_orig.iter().enumerate() {
        assert!(sat_scc.add_orig_clause_lrat((i as u64) + 1, cl));
    }
    let (ok_scc, _) = sat_scc.els_lrat(&[false, false], None);
    assert!(!ok_scc, "contradictory 2-SAT SCC must be refuted directly in els_lrat");
    let cert_scc = sat_scc.take_lrat().unwrap().finish_cert([0xEF; 32]).unwrap();
    check_raw_lrat(2, &scc_orig, &cert_scc)
        .unwrap_or_else(|e| panic!("ELS contradictory-SCC LRAT failed: {e}"));

    // 2. SAT formula with BVE variable elimination -> must reconstruct exact model for ALL orig clauses!
    let sat_nvars = 8usize;
    let sat_orig: Vec<Vec<Lit>> = vec![
        // v0 <-> v1 (ELS)
        vec![v(0).neg(), v(1)],
        vec![v(1).neg(), v(0)],
        // Intermediate variable v2 = (v0 & v3) (BVE candidate!)
        vec![v(2).neg(), v(0)],
        vec![v(2).neg(), v(3)],
        vec![v(2), v(0).neg(), v(3).neg()],
        // Intermediate variable v4 = (v2 | v5) (BVE candidate!)
        vec![v(4).neg(), v(2), v(5)],
        vec![v(4), v(2).neg()],
        vec![v(4), v(5).neg()],
        // Output constraints forcing v4 = true, v5 = false -> forces v2 = true -> v0 = v1 = v3 = true!
        vec![v(4)],
        vec![v(5).neg()],
        // Extra clause with pure literal v6 + v7
        vec![v(6), v(7)],
        vec![v(6), v(7).neg()],
    ];
    let mut sat2 = SatSolver::with_capacity(sat_nvars, sat_orig.len());
    sat2.reserve_vars(sat_nvars);
    sat2.enable_lrat(sat_orig.len() as u64, DEFAULT_CERT_MAX_BYTES);
    for (i, cl) in sat_orig.iter().enumerate() {
        assert!(sat2.add_orig_clause_lrat((i as u64) + 1, cl));
    }
    let mut prot_sat = vec![false; sat_nvars];
    prot_sat[0] = true; // protect primary input v0
    prot_sat[3] = true; // protect primary input v3
    let (ok_e2, _) = sat2.els_lrat(&prot_sat, None);
    assert!(ok_e2);
    assert!(sat2.subsume_and_strengthen_lrat(10_000, None));
    assert!(sat2.bve_lrat(&prot_sat, 128, None));
    assert!(
        (0..sat_nvars).any(|idx| sat2.is_eliminated(idx)),
        "expected BVE to eliminate at least one unprotected variable"
    );
    assert!(sat2.vivify_lrat(64, true, None));
    assert_eq!(sat2.solve(), SolveStatus::Sat);
    assert!(sat2.verify_model());
    // Verify EVERY single original clause directly against the reconstructed assignment!
    for (ci, cl) in sat_orig.iter().enumerate() {
        assert!(
            cl.iter().any(|&lit| sat2.lit_val(lit) == 1),
            "reconstructed BVE model falsified original clause {ci}: {cl:?}"
        );
    }
}

#[test]
fn lrat_incremental_append_orig_clauses_with_id_shift() {
    // Base formula: `v0 <-> v1`, `v1 <-> v2` (4 clauses). Derive lemma `[!v0, v2]` on base!
    let v = |i: usize| Lit::pos(i);
    let base: Vec<Vec<Lit>> = vec![
        vec![v(0).neg(), v(1)],
        vec![v(1).neg(), v(0)],
        vec![v(1).neg(), v(2)],
        vec![v(2).neg(), v(1)],
    ];
    let mut sat = SatSolver::with_capacity(3, 8);
    sat.reserve_vars(3);
    sat.enable_lrat(base.len() as u64, DEFAULT_CERT_MAX_BYTES);
    for (i, cl) in base.iter().enumerate() {
        assert!(sat.add_orig_clause_lrat((i as u64) + 1, cl));
    }
    assert_eq!(sat.prove_clause_lrat(&[v(0).neg(), v(2)], 16, None), ProveClauseOutcome::Proved);
    assert_eq!(sat.prove_clause_lrat(&[v(0), v(2).neg()], 16, None), ProveClauseOutcome::Proved);

    // Clone base solver and append 2 conflicting suffix original clauses: `[v0]` and `[!v2]`!
    let suffix: Vec<Vec<Lit>> = vec![vec![v(0)], vec![v(2).neg()]];
    let suffix_refs: Vec<&[Lit]> = suffix.iter().map(Vec::as_slice).collect();
    let mut branch = sat.clone();
    let ok = branch.append_orig_clauses_lrat(base.len() as u64, &suffix_refs).unwrap();
    let st = if ok { branch.solve() } else { SolveStatus::Unsat };
    assert_eq!(st, SolveStatus::Unsat);

    let mut combined = base.clone();
    combined.extend(suffix);
    let cert = branch.take_lrat().unwrap().finish_cert([0x77; 32]).unwrap();
    check_raw_lrat(3, &combined, &cert)
        .unwrap_or_else(|e| panic!("incremental shifted LRAT check failed: {e}"));
}

#[test]
fn certified_parallel_portfolio_max_threads_4_unsat_and_sat() {
    // Build an 8-bit multiplier distributivity miter: `a * b + a * 3 != a * (b + 3)` (UNSAT)
    // and buggy variant `a * b + a * 3 != a * (b + 4)` (SAT), both reaching final CDCL.
    fn build_mul_miter(rhs_const: u64) -> Vec<u8> {
        let mut b = EvbdBuilder::new();
        let a = b.sym_bv("a", 8);
        let bv = b.sym_bv("b", 8);
        let c3 = b.bv_u64(3, 8);
        let cr = b.bv_u64(rhs_const, 8);
        let ab = b.binary(OP_BMUL, SORT_BV, 8, a, bv);
        let a3 = b.binary(OP_BMUL, SORT_BV, 8, a, c3);
        let lhs = b.binary(OP_BADD, SORT_BV, 8, ab, a3);
        let sum = b.binary(OP_BADD, SORT_BV, 8, bv, cr);
        let rhs = b.binary(OP_BMUL, SORT_BV, 8, a, sum);
        let ne = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, rhs);
        b.finish(&[ne])
    }

    let unsat_slab = build_mul_miter(3);
    let res = solve_evbd_certified(
        &unsat_slab,
        15_000,
        false,
        true,
        false,
        4,
        CutPlanOptions::default(),
        DEFAULT_CERT_MAX_BYTES,
    )
    .unwrap();
    assert_eq!(res.solve.status, SolveStatus::Unsat);
    match res.cert {
        CertOutcome::Certified(art) => {
            assert!(art.bytes.len() >= CERT_HEADER_SIZE);
            assert_eq!(&art.bytes[0..8], CERT_MAGIC);
            let hdr_vars = u32::from_le_bytes(art.bytes[12..16].try_into().unwrap());
            let hdr_orig = u64::from_le_bytes(art.bytes[16..24].try_into().unwrap());
            let hdr_steps = u64::from_le_bytes(art.bytes[24..32].try_into().unwrap());
            assert_eq!(hdr_vars, art.num_vars);
            assert_eq!(hdr_orig, art.num_orig_clauses);
            assert_eq!(hdr_steps, art.num_steps);
            assert!(art.num_steps >= 1);
            assert_eq!(&art.bytes[32..64], &sha256_bytes(&unsat_slab));
        }
        other => panic!("expected Certified with max_threads=4, got {other:?}"),
    }

    // SAT check with max_threads=4: verify exact model soundness.
    let sat_slab = build_mul_miter(4);
    let sat_res = solve_evbd_certified(
        &sat_slab,
        15_000,
        true,
        true,
        false,
        4,
        CutPlanOptions::default(),
        DEFAULT_CERT_MAX_BYTES,
    )
    .unwrap();
    assert_eq!(sat_res.solve.status, SolveStatus::Sat);
    assert!(matches!(sat_res.cert, CertOutcome::NotApplicable));
    let parse_u8 = |name: &str| -> u8 {
        match sat_res.solve.model.get(name) {
            Some(ModelVal::BvHex(h)) => u8::from_str_radix(h.trim_start_matches("0x"), 16).unwrap(),
            other => panic!("unexpected model val for {name}: {other:?}"),
        }
    };
    let va = parse_u8("a");
    let vb = parse_u8("b");
    let lhs = va.wrapping_mul(vb).wrapping_add(va.wrapping_mul(3));
    let rhs = va.wrapping_mul(vb.wrapping_add(4));
    assert_ne!(lhs, rhs, "4-thread SAT model must genuinely falsify equality");
}

#[test]
fn lrat_3tier_lbd_and_periodic_inprocessing_strict_check() {
    // PHP(9, 8) + binary equivalence chain triggers reduce_db() (3-tier LBD + watch compaction)
    // and periodic level-0 certified inprocessing (els_lrat + vivify_lrat), strictly checked.
    let (php_vars, mut clauses) = build_php(8);
    let extra_base = php_vars;
    let total_vars = php_vars + 3;
    let x0 = Lit::pos(0);
    let e0 = Lit::pos(extra_base);
    let e1 = Lit::pos(extra_base + 1);
    let e2 = Lit::pos(extra_base + 2);
    // Equivalence chain x0 <-> e0 <-> e1 and e2 clause
    clauses.push(vec![x0.neg(), e0]);
    clauses.push(vec![e0.neg(), x0]);
    clauses.push(vec![e0.neg(), e1]);
    clauses.push(vec![e1.neg(), e0]);
    clauses.push(vec![e1, e2, Lit::pos(1)]);

    let mut prot = vec![false; total_vars];
    for i in 0..php_vars {
        prot[i] = true;
    }

    let mut sat = SatSolver::with_capacity(total_vars, clauses.len());
    sat.reserve_vars(total_vars);
    sat.set_protected_vars(&prot);
    sat.enable_lrat(clauses.len() as u64, DEFAULT_CERT_MAX_BYTES);
    for (i, cl) in clauses.iter().enumerate() {
        assert!(sat.add_orig_clause_lrat((i as u64) + 1, cl));
    }
    assert_eq!(sat.solve(), SolveStatus::Unsat);
    assert!(
        sat.stats.conflicts >= 2500,
        "expected PHP(9,8) to exercise reduce_db & periodic inprocessing, got {}",
        sat.stats.conflicts
    );
    let cert = sat.take_lrat().unwrap().finish_cert([0x55; 32]).unwrap();
    check_raw_lrat(total_vars as u32, &clauses, &cert)
        .unwrap_or_else(|e| panic!("3-tier LBD + periodic inprocessing LRAT check failed: {e}"));
}

#[test]
fn vivify_false_literal_with_another_clause_literal_in_its_reason() {
    let [a, b, c, x] = [0, 1, 2, 3].map(Lit::pos);
    for via in [c, c.neg()] {
        // Vivifying (a | b | c) decides !a, implying x -> (+/-c) -> !b.
        // The RUP check for (a | c) already assumes !c, so replaying that
        // chain directly would conflict early or encounter a satisfied hint.
        let orig = [
            vec![a, b, c],
            vec![a, x],
            vec![x.neg(), via],
            vec![via.neg(), b.neg()],
            vec![c.neg()],
            vec![a.neg()],
        ];
        let mut sat = SatSolver::with_capacity(4, orig.len());
        sat.reserve_vars(4);
        sat.enable_lrat(orig.len() as u64, DEFAULT_CERT_MAX_BYTES);
        for (i, cl) in orig[..4].iter().enumerate() {
            assert!(sat.add_orig_clause_lrat(i as u64 + 1, cl));
        }
        assert!(sat.vivify_lrat(1, true, None));
        assert!(sat.add_orig_clause_lrat(5, &orig[4]));
        assert!(!sat.add_orig_clause_lrat(6, &orig[5]));
        let cert = sat.take_lrat().unwrap().into_cert([0; 32]).unwrap();
        check_raw_lrat(4, &orig, &cert).unwrap();
    }
}
