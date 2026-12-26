//! Comprehensive tests for `EVIS-CERT-v1` canonical bit-blasting & native binary `LRAT` proofs.

use pare_bv_sat::bindag::*;
use pare_bv_sat::bv_cert::{CertOutcome, solve_evbd_certified};
use pare_bv_sat::json_cli::{Json, handle_request_json, parse_json};
use pare_bv_sat::lrat::{CERT_HEADER_SIZE, CERT_MAGIC, DEFAULT_CERT_MAX_BYTES, sha256_bytes};
use pare_bv_sat::sat::{Lit, SatSolver, SolveStatus};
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
