//! End-to-end tests for opt-in `EVIS-CERT-v1` LRAT certification on discovery RPCs:
//! `abduce_guard`, `abduce_invariant`, and `cegis_synth`.
//!
//! Verifies:
//! 1. `ping` advertises `"discovery_lrat_cert_v1": true` alongside `"lrat_cert_v1": true`.
//! 2. 100% backwards-compatible default parity when `emit_cert` is omitted or `false`.
//! 3. Valid `EVIS-CERT-v1` certificates + `obligation_evbd_b64` blobs for `abduce_guard`,
//!    all 3 inductive obligations of `abduce_invariant` (`init`, `inductive`, `safety`),
//!    and both equivalence & predicate modes of `cegis_synth` (including wide BV128 constants,
//!    local `define-fun`, capture-avoiding `let`, `precond_smt2`, and `param_constraints_smt2`).
//! 4. Graceful `budget_exceeded` and `unsupported` (Arrays / UF) handling without breaking discovery.
//! 5. Independent zero-trust verification against real `evis-cert-check` (when installed) plus
//!    strict 1-byte mutation rejection on certificates, EVBDs, guards, invariants, and parameters.

use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use pare_bv_sat::bindag::decode_base64;
use pare_bv_sat::bv_cert::CertOutcome;
use pare_bv_sat::json_cli::{Json, handle_request_json, parse_json};
use pare_bv_sat::lrat::{CERT_HEADER_SIZE, CERT_MAGIC, DEFAULT_CERT_MAX_BYTES, bytes_to_hex, sha256_bytes};
use pare_bv_sat::smt2_parser::{
    AbduceInvariantRequest, CegisSynthRequest, ModelVal, PhiVar, SynthVar,
    certify_abduce_guard, certify_abduce_invariant, certify_cegis_synth,
};

const DEFAULT_CHECKER_PATH: &str =
    "/home/micah/work/eviscerate/tools/evis_cert_check/target/release/evis-cert-check";

struct ExternalChecker {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl ExternalChecker {
    fn try_spawn() -> Option<Self> {
        let path = std::env::var("EVIS_CERT_CHECK")
            .map(PathBuf::from)
            .ok()
            .filter(|p| p.exists())
            .or_else(|| {
                let p = PathBuf::from(DEFAULT_CHECKER_PATH);
                p.exists().then_some(p)
            })?;
        let mut child = Command::new(path)
            .arg("--serve")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .expect("failed spawning evis-cert-check --serve");
        let mut stdin = child.stdin.take().unwrap();
        let mut stdout = BufReader::new(child.stdout.take().unwrap());
        writeln!(stdin, "PING").unwrap();
        stdin.flush().unwrap();
        let mut line = String::new();
        stdout.read_line(&mut line).unwrap();
        assert!(
            line.contains("\"ok\":true") && line.contains("EVIS-CERT-v1"),
            "unexpected evis-cert-check PING reply: {line}"
        );
        Some(Self {
            child,
            stdin,
            stdout,
        })
    }

    fn verify(&mut self, evbd: &[u8], cert: &[u8]) -> Result<String, String> {
        writeln!(self.stdin, "V {} {}", evbd.len(), cert.len()).unwrap();
        self.stdin.write_all(evbd).unwrap();
        self.stdin.write_all(cert).unwrap();
        self.stdin.flush().unwrap();
        let mut line = String::new();
        self.stdout.read_line(&mut line).unwrap();
        let trimmed = line.trim().to_string();
        if trimmed.contains("\"verified\":true") {
            Ok(trimmed)
        } else {
            Err(trimmed)
        }
    }
}

impl Drop for ExternalChecker {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn assert_no_cert_keys(obj: &BTreeMap<String, Json>) {
    for k in [
        "cert_status",
        "cert_format",
        "cert_b64",
        "cert_sha256",
        "cert_bytes",
        "cert_num_vars",
        "cert_num_orig_clauses",
        "cert_num_steps",
        "cert_reason",
        "cert_elapsed_ms",
        "obligation_evbd_b64",
        "obligation_evbd_sha256",
        "obligation_evbd_bytes",
        "certs",
    ] {
        assert!(
            !obj.contains_key(k),
            "default (emit_cert=false) response must not contain '{k}'"
        );
    }
}

/// Validate every cryptographic/structural invariant on a certified JSON obligation object
/// AND verify `(evbd, cert)` + 1-byte mutations against real `evis-cert-check` when available.
fn assert_certified_obligation(
    obj: &BTreeMap<String, Json>,
    checker: &mut Option<ExternalChecker>,
    label: &str,
) -> (Vec<u8>, Vec<u8>) {
    assert_eq!(
        obj.get("cert_status"),
        Some(&Json::Str("certified".into())),
        "{label}: expected certified, got {obj:?}"
    );
    assert_eq!(
        obj.get("cert_format"),
        Some(&Json::Str("EVIS-CERT-v1".into())),
        "{label}: wrong cert_format"
    );

    let cert = decode_base64(obj.get("cert_b64").unwrap().as_str().unwrap()).unwrap();
    let evbd = decode_base64(obj.get("obligation_evbd_b64").unwrap().as_str().unwrap()).unwrap();

    assert_eq!(
        obj.get("cert_bytes").unwrap().as_u64().unwrap() as usize,
        cert.len(),
        "{label}: cert_bytes mismatch"
    );
    assert_eq!(
        obj.get("cert_sha256").unwrap().as_str().unwrap(),
        bytes_to_hex(&sha256_bytes(&cert)),
        "{label}: cert_sha256 mismatch"
    );
    assert_eq!(
        obj.get("obligation_evbd_bytes").unwrap().as_u64().unwrap() as usize,
        evbd.len(),
        "{label}: obligation_evbd_bytes mismatch"
    );
    let evbd_hash = sha256_bytes(&evbd);
    assert_eq!(
        obj.get("obligation_evbd_sha256").unwrap().as_str().unwrap(),
        bytes_to_hex(&evbd_hash),
        "{label}: obligation_evbd_sha256 mismatch"
    );
    assert!(cert.len() >= CERT_HEADER_SIZE);
    assert_eq!(&cert[0..8], CERT_MAGIC);
    assert_eq!(&cert[32..64], &evbd_hash);
    assert!(obj.get("cert_num_steps").unwrap().as_u64().unwrap() >= 1);

    if let Some(chk) = checker.as_mut() {
        chk.verify(&evbd, &cert)
            .unwrap_or_else(|e| panic!("{label}: evis-cert-check rejected valid proof: {e}"));

        // 1-byte mutation in certificate SHA-256 binding MUST be rejected
        let mut bad_hdr = cert.clone();
        bad_hdr[40] ^= 0x01;
        assert!(
            chk.verify(&evbd, &bad_hdr).is_err(),
            "{label}: evis-cert-check failed to reject mutated header SHA-256"
        );

        // 1-byte mutation in certificate LRAT proof body MUST be rejected
        if cert.len() > CERT_HEADER_SIZE {
            let mut bad_body = cert.clone();
            let mid = CERT_HEADER_SIZE + (cert.len() - CERT_HEADER_SIZE) / 2;
            bad_body[mid] ^= 0x01;
            assert!(
                chk.verify(&evbd, &bad_body).is_err(),
                "{label}: evis-cert-check failed to reject mutated LRAT body byte"
            );
        }

        // 1-byte truncation of certificate MUST be rejected
        let trunc = &cert[..cert.len() - 1];
        assert!(
            chk.verify(&evbd, trunc).is_err(),
            "{label}: evis-cert-check failed to reject truncated cert"
        );

        // 1-byte mutation in EVBD slab MUST be rejected
        let mut bad_evbd = evbd.clone();
        let last = bad_evbd.len() - 1;
        bad_evbd[last] ^= 0x01;
        assert!(
            chk.verify(&bad_evbd, &cert).is_err(),
            "{label}: evis-cert-check failed to reject mutated EVBD slab"
        );
    }

    (evbd, cert)
}

#[test]
fn ping_advertises_discovery_lrat_cert_v1() {
    let pong = parse_json(&handle_request_json(r#"{"cmd":"ping"}"#, None)).unwrap();
    let pobj = pong.as_obj().unwrap();
    assert_eq!(pobj.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(pobj.get("evbd_v1"), Some(&Json::Bool(true)));
    assert_eq!(pobj.get("lrat_cert_v1"), Some(&Json::Bool(true)));
    assert_eq!(pobj.get("discovery_lrat_cert_v1"), Some(&Json::Bool(true)));
}

#[test]
fn abduce_guard_default_parity_and_certified_all_modes() {
    let mut checker = ExternalChecker::try_spawn();

    // 1. Default parity (`emit_cert` omitted vs `false`) on 64-bit pointer no-wrap guard
    let base_ptr = "(set-logic QF_BV)(declare-const base (_ BitVec 64))(declare-const len (_ BitVec 64))(assert (bvule base #x00007ffffffff000))";
    let bad_ptr = "(bvult (bvadd base len) base)";
    for suffix in ["", r#","emit_cert":false"#] {
        let req = format!(
            r#"{{"cmd":"abduce_guard","smt2":"{base_ptr}","bad":"{bad_ptr}","var":"len","mode":"ule","timeout_ms":5000{suffix}}}"#
        );
        let resp = parse_json(&handle_request_json(&req, None)).unwrap();
        let o = resp.as_obj().unwrap();
        assert_eq!(o["ok"], Json::Bool(true));
        assert_eq!(o["status"], Json::Str("proved".into()));
        assert_eq!(o["bound"].as_u64().unwrap(), 0xffff_8000_0000_0fff);
        assert_eq!(o["guard_smt2"], Json::Str("(bvule len #xffff800000000fff)".into()));
        assert_no_cert_keys(o);
    }

    // 2. Certified `abduce_guard` across all modes: ule, uge, nonzero, rel_ult, rel_ule, no_uadd_ovf, always, and local define-fun
    let cases = [
        (
            "ule_64bit_ptr",
            format!(
                r#"{{"cmd":"abduce_guard","smt2":"{base_ptr}","bad":"{bad_ptr}","var":"len","mode":"ule","emit_cert":true,"timeout_ms":5000}}"#
            ),
            "proved",
            "(bvule len #xffff800000000fff)",
        ),
        (
            "uge_16bit",
            r##"{"cmd":"abduce_guard","smt2":"(declare-const n (_ BitVec 16))","bad":"(bvult n (_ bv100 16))","var":"n","mode":"uge","emit_cert":true}"##
                .to_string(),
            "proved",
            "(bvuge n #x0064)",
        ),
        (
            "nonzero_bvurem",
            r##"{"cmd":"abduce_guard","smt2":"(declare-const x (_ BitVec 8))(declare-const d (_ BitVec 8))","bad":"(bvuge (bvurem x d) d)","var":"d","mode":"nonzero","emit_cert":true}"##
                .to_string(),
            "proved",
            "(distinct d #x00)",
        ),
        (
            "rel_ult_gap3",
            r##"{"cmd":"abduce_guard","smt2":"(declare-const x (_ BitVec 8))(declare-const y (_ BitVec 8))","bad":"(or (bvuge x y) (bvule (bvsub y x) #x03))","var":"x","var2":"y","mode":"rel_ult","emit_cert":true}"##
                .to_string(),
            "proved",
            "(and (bvuge (bvadd x #x03) x) (bvult (bvadd x #x03) y))",
        ),
        (
            "rel_ule_gap1",
            r##"{"cmd":"abduce_guard","smt2":"(declare-const x (_ BitVec 8))(declare-const y (_ BitVec 8))","bad":"(bvuge x y)","var":"x","var2":"y","mode":"rel_ule","emit_cert":true}"##
                .to_string(),
            "proved",
            "(and (bvuge (bvadd x #x01) x) (bvule (bvadd x #x01) y))",
        ),
        (
            "no_uadd_ovf_headroom8",
            r##"{"cmd":"abduce_guard","smt2":"(declare-const x (_ BitVec 8))(declare-const y (_ BitVec 8))","bad":"(or (bvult (bvadd x y) x) (bvugt (bvadd x y) #xf7))","var":"x","var2":"y","mode":"no_uadd_ovf","emit_cert":true}"##
                .to_string(),
            "proved",
            "(and (bvuge (bvadd x y) x) (bvule (bvadd x y) #xf7))",
        ),
        (
            "always_div_rem_identity",
            r##"{"cmd":"abduce_guard","smt2":"(declare-const x (_ BitVec 8))(declare-const d (_ BitVec 8))","bad":"(distinct (bvadd (bvmul (bvudiv x d) d) (bvurem x d)) x)","var":"d","mode":"nonzero","emit_cert":true}"##
                .to_string(),
            "always",
            "true",
        ),
        (
            "bad_with_local_define_fun",
            r##"{"cmd":"abduce_guard","smt2":"(declare-const x (_ BitVec 8))","bad":"(define-fun is_hi ((v (_ BitVec 8))) Bool (bvugt v #x20)) (is_hi x)","var":"x","mode":"ule","emit_cert":true}"##
                .to_string(),
            "proved",
            "(bvule x #x20)",
        ),
    ];

    let mut ptr_cert_pair = None;
    for (label, req, exp_status, exp_guard) in cases {
        let resp = parse_json(&handle_request_json(&req, None)).unwrap();
        let o = resp.as_obj().unwrap();
        assert_eq!(o["ok"], Json::Bool(true), "{label}: {o:?}");
        assert_eq!(o["status"], Json::Str(exp_status.into()), "{label}");
        assert_eq!(o["guard_smt2"], Json::Str(exp_guard.into()), "{label}");
        let pair = assert_certified_obligation(o, &mut checker, label);
        if label == "ule_64bit_ptr" {
            ptr_cert_pair = Some(pair);
        }
    }

    // 3. Semantic tamper test: weakening the exact tightest pointer guard by +1 (`0xffff_8000_0000_1000`)
    //    MUST fail certification (obligation is SAT!)
    let weakened = certify_abduce_guard(
        base_ptr,
        bad_ptr,
        "(bvule len #xffff800000001000)",
        5_000,
        DEFAULT_CERT_MAX_BYTES,
    );
    assert!(
        weakened.is_err(),
        "weakened guard (bound + 1) must be SAT and refused by certify_abduce_guard"
    );
    assert!(ptr_cert_pair.is_some());

    // 4. Non-applicable statuses (`vacuous`, `unsatisfiable`) return `cert_status: "not_applicable"`
    let vac_req = r##"{"cmd":"abduce_guard","smt2":"(declare-const x (_ BitVec 8))(assert (= x #x01))(assert (= x #x02))","bad":"false","var":"x","mode":"ule","emit_cert":true}"##;
    let vac_resp = parse_json(&handle_request_json(vac_req, None)).unwrap();
    let vo = vac_resp.as_obj().unwrap();
    assert_eq!(vo["status"], Json::Str("vacuous".into()));
    assert_eq!(vo["cert_status"], Json::Str("not_applicable".into()));
    assert!(!vo.contains_key("cert_b64"));

    let unsat_req = r##"{"cmd":"abduce_guard","smt2":"(declare-const x (_ BitVec 8))(assert (= x #x00))","bad":"(= x #x00)","var":"x","mode":"nonzero","emit_cert":true}"##;
    let unsat_resp = parse_json(&handle_request_json(unsat_req, None)).unwrap();
    let uo = unsat_resp.as_obj().unwrap();
    assert_eq!(uo["status"], Json::Str("unsatisfiable".into()));
    assert_eq!(uo["cert_status"], Json::Str("not_applicable".into()));
    assert!(!uo.contains_key("cert_b64"));
}

#[test]
fn abduce_invariant_default_parity_and_certified_triple_obligations() {
    let mut checker = ExternalChecker::try_spawn();

    // 1. Default parity (`emit_cert` omitted and `false`)
    for suffix in ["", r#","emit_cert":false"#] {
        let req = format!(
            r##"{{"cmd":"abduce_invariant","phi_vars":[{{"name":"i","next_name":"ii","width":8}}],"base_smt2":"(declare-const n (_ BitVec 8))","init_smt2":"(assert (= i #x00))","step_smt2":"(= ii (bvadd i #x01))","exit_smt2":"(bvuge i n)","bad_smt2":"(bvugt i n)"{suffix}}}"##
        );
        let resp = parse_json(&handle_request_json(&req, None)).unwrap();
        let o = resp.as_obj().unwrap();
        assert_eq!(o["ok"], Json::Bool(true));
        assert_eq!(o["status"], Json::Str("proved".into()));
        assert_no_cert_keys(o);
    }

    // 2. Certified triple obligations across 4 distinct loop archetypes:
    //    (a) Bounded counter loop with exit_smt2
    //    (b) Relational two-counter loop (multi-round Houdini)
    //    (c) Capture-avoiding `let` shadowing invariant
    //    (d) Empty conjunction invariant (`true`)
    let cases = [
        (
            "bounded_counter_with_exit",
            r##"{"cmd":"abduce_invariant","phi_vars":[{"name":"i","next_name":"ii","width":8}],"base_smt2":"(declare-const n (_ BitVec 8))","init_smt2":"(assert (= i #x00))","step_smt2":"(= ii (bvadd i #x01))","exit_smt2":"(bvuge i n)","bad_smt2":"(bvugt i n)","emit_cert":true}"##,
        ),
        (
            "relational_two_counter",
            r##"{"cmd":"abduce_invariant","phi_vars":[["lo","lo2",8],["hi","hi2",8]],"init_smt2":"(bvult lo hi)","step_smt2":"(and (bvult lo hi) (= lo2 (bvadd lo #x01)) (= hi2 hi))","bad_smt2":"(bvugt lo hi)","emit_cert":true}"##,
        ),
        (
            "capture_avoiding_let_shadow",
            r##"{"cmd":"abduce_invariant","phi_vars":[{"name":"i","next_name":"ii","width":8},["ix","ix2",8]],"init_smt2":"(and (= i #x00) (= ix #x01))","step_smt2":"(and (= ii (bvadd i #x02)) (= ix2 ix))","bad_smt2":"(= ((_ extract 0 0) i) #b1)","candidate_preds":["(let ((ii #x00)) (= (bvand |i| #x01) ii))"],"emit_cert":true}"##,
        ),
        (
            "empty_conjunction_true",
            r##"{"cmd":"abduce_invariant","phi_vars":[["i","j",8]],"init_smt2":"true","step_smt2":"(= j (bvadd i #x01))","bad_smt2":"false","emit_cert":true}"##,
        ),
    ];

    for (label, req) in cases {
        let resp = parse_json(&handle_request_json(req, None)).unwrap();
        let o = resp.as_obj().unwrap();
        assert_eq!(o["ok"], Json::Bool(true), "{label}: {o:?}");
        assert_eq!(o["status"], Json::Str("proved".into()), "{label}");
        assert_eq!(o["cert_status"], Json::Str("certified".into()), "{label}");
        assert_eq!(o["cert_format"], Json::Str("EVIS-CERT-v1".into()), "{label}");

        let certs = o["certs"].as_obj().unwrap();
        assert_eq!(certs.len(), 3, "{label}: expected exactly 3 obligations");
        let (init_evbd, init_cert) = assert_certified_obligation(
            certs["init"].as_obj().unwrap(),
            &mut checker,
            &format!("{label}.init"),
        );
        let (_ind_evbd, ind_cert) = assert_certified_obligation(
            certs["inductive"].as_obj().unwrap(),
            &mut checker,
            &format!("{label}.inductive"),
        );
        let (safety_evbd, safety_cert) = assert_certified_obligation(
            certs["safety"].as_obj().unwrap(),
            &mut checker,
            &format!("{label}.safety"),
        );
        assert_eq!(
            o["cert_bytes"].as_u64().unwrap() as usize,
            init_cert.len() + ind_cert.len() + safety_cert.len(),
            "{label}: top-level cert_bytes must equal sum of all 3 obligations"
        );

        // Cross-obligation substitution attack: pairing `init` cert with `safety` EVBD MUST fail!
        if let Some(chk) = checker.as_mut() {
            if init_evbd != safety_evbd {
                assert!(
                    chk.verify(&safety_evbd, &init_cert).is_err(),
                    "{label}: cross-obligation cert swap must be rejected"
                );
            }
        }
    }

    // 3. Semantic tamper test on invariant: corrupting the invariant breaks at least one obligation!
    let base_inv_req = AbduceInvariantRequest {
        phi_vars: vec![PhiVar {
            name: "i".into(),
            next_name: "ii".into(),
            width: 8,
        }],
        base_smt2: "(declare-const n (_ BitVec 8))".into(),
        init_smt2: "(assert (= i #x00))".into(),
        step_smt2: "(= ii (bvadd i #x01))".into(),
        exit_smt2: "(bvuge i n)".into(),
        bad_smt2: "(bvugt i n)".into(),
        candidate_preds: Vec::new(),
        timeout_ms: 5_000,
    };
    // Weakening invariant to `true` breaks safety!
    assert!(
        certify_abduce_invariant(&base_inv_req, &[], 5_000, DEFAULT_CERT_MAX_BYTES).is_err(),
        "corrupted weak invariant must be rejected on safety"
    );
    // Strengthening invariant to `(= i #x00)` breaks inductive preservation!
    assert!(
        certify_abduce_invariant(
            &base_inv_req,
            &["(= i #x00)".to_string()],
            5_000,
            DEFAULT_CERT_MAX_BYTES
        )
        .is_err(),
        "corrupted over-strong invariant must be rejected on inductive step"
    );
    // Wrong invariant `(= i #x01)` breaks initiation!
    assert!(
        certify_abduce_invariant(
            &base_inv_req,
            &["(= i #x01)".to_string()],
            5_000,
            DEFAULT_CERT_MAX_BYTES
        )
        .is_err(),
        "corrupted false-init invariant must be rejected on initiation"
    );

    // 4. Non-proved statuses (`vacuous`, `failed`) return `cert_status: "not_applicable"` without `certs`
    let failed_req = r##"{"cmd":"abduce_invariant","phi_vars":[["i","ii",8]],"init_smt2":"(= i #x00)","step_smt2":"(= ii (bvadd i #x01))","bad_smt2":"(bvugt i #x2a)","emit_cert":true}"##;
    let failed_resp = parse_json(&handle_request_json(failed_req, None)).unwrap();
    let fo = failed_resp.as_obj().unwrap();
    assert_eq!(fo["status"], Json::Str("failed".into()));
    assert_eq!(fo["cert_status"], Json::Str("not_applicable".into()));
    assert!(!fo.contains_key("certs"));
}

#[test]
fn cegis_synth_default_parity_and_certified_equivalence_and_predicate() {
    let mut checker = ExternalChecker::try_spawn();

    // 1. Default parity (`emit_cert` omitted and `false`) on 16-bit magic-constant division!
    let magic_div_base = r##""cmd":"cegis_synth","params":[["M",17]],"inputs":[{"name":"x","width":16}],"spec_smt2":"(bvudiv x (_ bv10 16))","sketch_smt2":"((_ extract 15 0) (bvlshr (bvmul ((_ zero_extend 20) x) ((_ zero_extend 19) M)) (_ bv19 36)))","seed_inputs":[{"x":10},{"x":65535},{"x":9},{"x":65530}],"max_rounds":32,"timeout_ms":10000"##;
    for suffix in ["", r#","emit_cert":false"#] {
        let req = format!("{{{magic_div_base}{suffix}}}");
        let resp = parse_json(&handle_request_json(&req, None)).unwrap();
        let o = resp.as_obj().unwrap();
        assert_eq!(o["ok"], Json::Bool(true));
        assert_eq!(o["status"], Json::Str("sat".into()));
        let m_hex = o["params"].as_obj().unwrap()["M"].as_str().unwrap();
        assert_eq!(u32::from_str_radix(&m_hex[2..], 16).unwrap(), 52429);
        assert_no_cert_keys(o);
    }

    // 2a. Certified 16-bit magic-constant division (BV17 param, bvudiv vs 36-bit bvmul!)
    let magic_req = format!("{{{magic_div_base},\"emit_cert\":true}}");
    let magic_resp = parse_json(&handle_request_json(&magic_req, None)).unwrap();
    let mo = magic_resp.as_obj().unwrap();
    assert_eq!(mo["status"], Json::Str("sat".into()));
    assert_certified_obligation(mo, &mut checker, "cegis_magic_div_16bit");

    // 2b. Certified VPTERNLOGD imm8 synthesis (local define-fun in sketch, let, concat, zext, extract, bvlshr)
    let vptern_req = r##"{
        "cmd": "cegis_synth",
        "params": [["imm", 8]],
        "inputs": [["a", 1], ["b", 1], ["c", 1]],
        "spec_smt2": "(bvor (bvand a b) (bvor (bvand a c) (bvand b c)))",
        "sketch_smt2": "(define-fun vptern ((imm (_ BitVec 8)) (a (_ BitVec 1)) (b (_ BitVec 1)) (c (_ BitVec 1))) (_ BitVec 1) (let ((idx ((_ zero_extend 5) (concat a (concat b c))))) ((_ extract 0 0) (bvlshr imm idx)))) (vptern imm a b c)",
        "emit_cert": true
    }"##;
    let vptern_resp = parse_json(&handle_request_json(vptern_req, None)).unwrap();
    let vo = vptern_resp.as_obj().unwrap();
    assert_eq!(vo["status"], Json::Str("sat".into()));
    assert_eq!(vo["params"].as_obj().unwrap()["imm"], Json::Str("0xe8".into()));
    assert_certified_obligation(vo, &mut checker, "cegis_vpternlogd");

    // 2c. Certified GFNI 8x8 GF(2) affine matrix (BV64 + BV8) bit-reverse ^ 0x5A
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
    let gfni_req = format!(
        r#"{{"cmd":"cegis_synth","params":[["M",64],["imm",8]],"inputs":[["x",8]],"spec_smt2":"{bitrev_spec}","sketch_smt2":"{gfni_sketch}","max_rounds":32,"timeout_ms":5000,"emit_cert":true}}"#
    );
    let gfni_resp = parse_json(&handle_request_json(&gfni_req, None)).unwrap();
    let go = gfni_resp.as_obj().unwrap();
    assert_eq!(go["status"], Json::Str("sat".into()));
    assert_eq!(go["params"].as_obj().unwrap()["imm"], Json::Str("0x5a".into()));
    assert_eq!(
        go["params"].as_obj().unwrap()["M"],
        Json::Str("0x0102040810204080".into())
    );
    assert_certified_obligation(go, &mut checker, "cegis_gfni_8x8_affine");

    // 2d. Certified VPSHUFB 256-byte charset biclique (BV128 wide OP_BNUM_WIDE constants + predicate mode + helpers!)
    let vpshufb_req = r##"{
        "cmd": "cegis_synth",
        "params": [["lo_lut", 128], ["hi_lut", 128]],
        "inputs": [["c", 8]],
        "helpers_smt2": "(define-fun lut16 ((lut (_ BitVec 128)) (nib (_ BitVec 4))) (_ BitVec 8) ((_ extract 7 0) (bvlshr lut (bvshl ((_ zero_extend 124) nib) (_ bv3 128)))))",
        "spec_smt2": "(let ((in_set (or (and (bvuge c #x30) (bvule c #x39)) (and (bvuge c #x41) (bvule c #x46)) (and (bvuge c #x61) (bvule c #x66)))) (lo (lut16 lo_lut ((_ extract 3 0) c))) (hi (lut16 hi_lut ((_ extract 7 4) c)))) (= in_set (distinct (bvand lo hi) #x00)))",
        "max_rounds": 64,
        "timeout_ms": 10000,
        "emit_cert": true
    }"##;
    let vpshufb_resp = parse_json(&handle_request_json(vpshufb_req, None)).unwrap();
    let so = vpshufb_resp.as_obj().unwrap();
    assert_eq!(so["status"], Json::Str("sat".into()));
    assert_certified_obligation(so, &mut checker, "cegis_vpshufb_128bit_predicate");

    // 2d. Certified 64-bit PCLMUL shift-XOR synthesis across all 2^64 inputs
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
    let clmul_req = format!(
        r#"{{"cmd":"cegis_synth","params":[["k",8]],"inputs":[["x",64]],"spec_smt2":"(bvxor (bvshl x (_ bv5 64)) (bvxor (bvshl x (_ bv2 64)) x))","sketch_smt2":"{clmul_sketch}","emit_cert":true}}"#
    );
    let clmul_resp = parse_json(&handle_request_json(&clmul_req, None)).unwrap();
    let co = clmul_resp.as_obj().unwrap();
    assert_eq!(co["status"], Json::Str("sat".into()));
    assert_eq!(co["params"].as_obj().unwrap()["k"], Json::Str("0x25".into()));
    assert_certified_obligation(co, &mut checker, "cegis_pclmul_64bit");

    // 2e. Certified synthesis with precond_smt2 + param_constraints_smt2 + Bool param & input
    let pre_pc_req = r##"{
        "cmd": "cegis_synth",
        "params": [{"name": "inv_flag", "sort": "Bool"}, ["mask", 8]],
        "inputs": [{"name": "en", "sort": "Bool"}, ["x", 8]],
        "param_constraints_smt2": "(and inv_flag (bvugt mask #x00))",
        "precond_smt2": "(and en (bvule x #x0f))",
        "spec_smt2": "(bvand x #x0f)",
        "sketch_smt2": "(ite inv_flag (bvand x mask) #x00)",
        "emit_cert": true
    }"##;
    let pre_pc_resp = parse_json(&handle_request_json(pre_pc_req, None)).unwrap();
    let po = pre_pc_resp.as_obj().unwrap();
    assert_eq!(po["status"], Json::Str("sat".into()));
    assert_certified_obligation(po, &mut checker, "cegis_precond_param_constr_bool");

    // 2f. Certified pure parameter synthesis (`inputs: []`)
    let no_inp_req = r##"{
        "cmd": "cegis_synth",
        "params": [["k", 8]],
        "spec_smt2": "(= (bvadd k #x05) #x2a)",
        "emit_cert": true
    }"##;
    let no_inp_resp = parse_json(&handle_request_json(no_inp_req, None)).unwrap();
    let no = no_inp_resp.as_obj().unwrap();
    assert_eq!(no["status"], Json::Str("sat".into()));
    assert_eq!(no["params"].as_obj().unwrap()["k"], Json::Str("0x25".into()));
    assert_certified_obligation(no, &mut checker, "cegis_zero_inputs");

    // 3. Semantic tamper test: mutating synthesized parameter `imm` from `0xe8` to `0xe9` MUST fail!
    let bad_cegis = certify_cegis_synth(
        &CegisSynthRequest {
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
            sketch_smt2: "(let ((idx ((_ zero_extend 5) (concat a (concat b c))))) ((_ extract 0 0) (bvlshr imm idx)))".into(),
            seed_inputs: Vec::new(),
            max_rounds: 16,
            timeout_ms: 5_000,
            max_threads: 1,
        },
        &BTreeMap::from([("imm".to_string(), ModelVal::BvHex("0xe9".to_string()))]),
        5_000,
        DEFAULT_CERT_MAX_BYTES,
    );
    assert!(
        bad_cegis.is_err(),
        "mutated synthesized parameter imm=0xe9 must be SAT and refused by certify_cegis_synth"
    );

    // 4. Infeasible `cegis_synth` (`status: "unsat"`) returns `cert_status: "not_applicable"`
    let unsat_req = r##"{
        "cmd": "cegis_synth",
        "params": [["k", 8]],
        "inputs": [["x", 8]],
        "spec_smt2": "(bvadd x #x01)",
        "sketch_smt2": "(bvxor x k)",
        "emit_cert": true
    }"##;
    let unsat_resp = parse_json(&handle_request_json(unsat_req, None)).unwrap();
    let uo = unsat_resp.as_obj().unwrap();
    assert_eq!(uo["status"], Json::Str("unsat".into()));
    assert_eq!(uo["cert_status"], Json::Str("not_applicable".into()));
    assert!(!uo.contains_key("cert_b64"));
}

#[test]
fn discovery_cert_budget_exceeded_and_unsupported_graceful_fallback() {
    // 1. `max_cert_bytes: 32` (and `cert_max_bytes: 32` alias) MUST keep discovery intact
    //    and report `cert_status: "budget_exceeded"` across ALL THREE discovery RPCs!
    for key in ["max_cert_bytes", "cert_max_bytes"] {
        let g_req = format!(
            r##"{{"cmd":"abduce_guard","smt2":"(declare-const n (_ BitVec 16))","bad":"(bvult n (_ bv100 16))","var":"n","mode":"uge","emit_cert":true,"{key}":32}}"##
        );
        let g_resp = parse_json(&handle_request_json(&g_req, None)).unwrap();
        let go = g_resp.as_obj().unwrap();
        assert_eq!(go["ok"], Json::Bool(true));
        assert_eq!(go["status"], Json::Str("proved".into()));
        assert_eq!(go["guard_smt2"], Json::Str("(bvuge n #x0064)".into()));
        assert_eq!(go["cert_status"], Json::Str("budget_exceeded".into()));
        assert!(go.contains_key("cert_reason"));
        assert!(!go.contains_key("cert_b64"));

        let i_req = format!(
            r##"{{"cmd":"abduce_invariant","phi_vars":[["i","ii",8]],"base_smt2":"(declare-const n (_ BitVec 8))","init_smt2":"(= i #x00)","step_smt2":"(= ii (bvadd i #x01))","exit_smt2":"(bvuge i n)","bad_smt2":"(bvugt i n)","emit_cert":true,"{key}":32}}"##
        );
        let i_resp = parse_json(&handle_request_json(&i_req, None)).unwrap();
        let io = i_resp.as_obj().unwrap();
        assert_eq!(io["ok"], Json::Bool(true));
        assert_eq!(io["status"], Json::Str("proved".into()));
        assert!(io.contains_key("invariant_smt2"));
        assert_eq!(io["cert_status"], Json::Str("budget_exceeded".into()));
        assert!(io.contains_key("cert_reason"));

        let c_req = format!(
            r##"{{"cmd":"cegis_synth","params":[["k",8]],"inputs":[["x",8]],"spec_smt2":"(bvxor x #x5a)","sketch_smt2":"(bvxor x k)","emit_cert":true,"{key}":32}}"##
        );
        let c_resp = parse_json(&handle_request_json(&c_req, None)).unwrap();
        let co = c_resp.as_obj().unwrap();
        assert_eq!(co["ok"], Json::Bool(true));
        assert_eq!(co["status"], Json::Str("sat".into()));
        assert_eq!(co["params"].as_obj().unwrap()["k"], Json::Str("0x5a".into()));
        assert_eq!(co["cert_status"], Json::Str("budget_exceeded".into()));
        assert!(co.contains_key("cert_reason"));
        assert!(!co.contains_key("cert_b64"));
    }

    // 2. Partial budget on `abduce_invariant`: enough for `init`, too small for all 3 combined!
    let full_inv_req = r##"{"cmd":"abduce_invariant","phi_vars":[["i","ii",8]],"base_smt2":"(declare-const n (_ BitVec 8))","init_smt2":"(= i #x00)","step_smt2":"(= ii (bvadd i #x01))","exit_smt2":"(bvuge i n)","bad_smt2":"(bvugt i n)","emit_cert":true}"##;
    let full_inv = parse_json(&handle_request_json(full_inv_req, None)).unwrap();
    let init_len = full_inv.as_obj().unwrap()["certs"].as_obj().unwrap()["init"]
        .as_obj()
        .unwrap()["cert_bytes"]
        .as_u64()
        .unwrap();
    let total_len = full_inv.as_obj().unwrap()["cert_bytes"].as_u64().unwrap();
    assert!(total_len > init_len);
    let tight_budget = init_len + 10;
    let tight_req = format!(
        r##"{{"cmd":"abduce_invariant","phi_vars":[["i","ii",8]],"base_smt2":"(declare-const n (_ BitVec 8))","init_smt2":"(= i #x00)","step_smt2":"(= ii (bvadd i #x01))","exit_smt2":"(bvuge i n)","bad_smt2":"(bvugt i n)","emit_cert":true,"max_cert_bytes":{tight_budget}}}"##
    );
    let tight_resp = parse_json(&handle_request_json(&tight_req, None)).unwrap();
    let to = tight_resp.as_obj().unwrap();
    assert_eq!(to["ok"], Json::Bool(true));
    assert_eq!(to["status"], Json::Str("proved".into()));
    assert_eq!(to["cert_status"], Json::Str("budget_exceeded".into()));

    // 3. Unsupported non-QF_BV (Arrays & UF) MUST keep discovery working cleanly
    //    and report `cert_status: "unsupported"` across ALL THREE discovery RPCs!
    let g_arr_req = r##"{
        "cmd": "abduce_guard",
        "smt2": "(declare-const mem (Array (_ BitVec 8) (_ BitVec 8)))(declare-const x (_ BitVec 8))(assert (= (select (store mem #x00 #x2a) #x00) #x2a))",
        "bad": "(bvugt x #x10)",
        "var": "x",
        "mode": "ule",
        "emit_cert": true
    }"##;
    let g_arr_resp = parse_json(&handle_request_json(g_arr_req, None)).unwrap();
    let gao = g_arr_resp.as_obj().unwrap();
    assert_eq!(gao["ok"], Json::Bool(true));
    assert_eq!(gao["status"], Json::Str("proved".into()));
    assert_eq!(gao["guard_smt2"], Json::Str("(bvule x #x10)".into()));
    assert_eq!(gao["cert_status"], Json::Str("unsupported".into()));
    assert!(gao.contains_key("cert_reason"));
    assert!(!gao.contains_key("cert_b64"));

    let g_uf_req = r##"{
        "cmd": "abduce_guard",
        "smt2": "(declare-fun f ((_ BitVec 8)) (_ BitVec 8))(declare-const x (_ BitVec 8))(assert (= (f #x00) (f #x00)))",
        "bad": "(bvugt x #x10)",
        "var": "x",
        "mode": "ule",
        "emit_cert": true
    }"##;
    let g_uf_resp = parse_json(&handle_request_json(g_uf_req, None)).unwrap();
    let guo = g_uf_resp.as_obj().unwrap();
    assert_eq!(guo["ok"], Json::Bool(true));
    assert_eq!(guo["status"], Json::Str("proved".into()));
    assert_eq!(guo["cert_status"], Json::Str("unsupported".into()));

    let i_arr_req = r##"{
        "cmd": "abduce_invariant",
        "phi_vars": [["i", "ii", 8]],
        "base_smt2": "(declare-const mem (Array (_ BitVec 8) (_ BitVec 8)))(declare-const n (_ BitVec 8))(assert (= (select (store mem #x00 #x01) #x00) #x01))",
        "init_smt2": "(= i #x00)",
        "step_smt2": "(= ii (bvadd i #x01))",
        "exit_smt2": "(bvuge i n)",
        "bad_smt2": "(bvugt i n)",
        "emit_cert": true
    }"##;
    let i_arr_resp = parse_json(&handle_request_json(i_arr_req, None)).unwrap();
    let iao = i_arr_resp.as_obj().unwrap();
    assert_eq!(iao["ok"], Json::Bool(true));
    assert_eq!(iao["status"], Json::Str("proved".into()));
    assert!(iao.contains_key("invariant_smt2"));
    assert_eq!(iao["cert_status"], Json::Str("unsupported".into()));
    assert!(iao.contains_key("cert_reason"));

    let c_arr_req = r##"{
        "cmd": "cegis_synth",
        "params": [["k", 8]],
        "inputs": [["x", 8]],
        "helpers_smt2": "(define-fun arr_id ((v (_ BitVec 8))) (_ BitVec 8) v)",
        "spec_smt2": "(bvxor (arr_id x) #x0f)",
        "sketch_smt2": "(bvxor x k)",
        "emit_cert": true
    }"##;
    // Sanity: pure BV helper certifies fine; now test an actual Array sort in cegis_synth!
    let c_ok = parse_json(&handle_request_json(c_arr_req, None)).unwrap();
    assert_eq!(c_ok.as_obj().unwrap()["cert_status"], Json::Str("certified".into()));

    let c_arr_rpc_req = r##"{
        "cmd": "cegis_synth",
        "params": [["k", 8]],
        "inputs": [["x", 8]],
        "helpers_smt2": "(define-fun rd ((m (Array (_ BitVec 8) (_ BitVec 8))) (i (_ BitVec 8))) (_ BitVec 8) (select m i))",
        "spec_smt2": "(bvxor x #x0f)",
        "sketch_smt2": "(bvxor x k)",
        "emit_cert": true
    }"##;
    let c_arr_rpc_resp = parse_json(&handle_request_json(c_arr_rpc_req, None)).unwrap();
    let cao = c_arr_rpc_resp.as_obj().unwrap();
    assert_eq!(cao["ok"], Json::Bool(true));
    assert_eq!(cao["status"], Json::Str("sat".into()));
    assert_eq!(cao["params"].as_obj().unwrap()["k"], Json::Str("0x0f".into()));
    assert_eq!(cao["cert_status"], Json::Str("unsupported".into()));
    assert!(cao.contains_key("cert_reason"));
    assert!(!cao.contains_key("cert_b64"));

    let c_uf_res = certify_cegis_synth(
        &CegisSynthRequest {
            params: vec![SynthVar { name: "k".into(), width: 8 }],
            inputs: vec![SynthVar { name: "x".into(), width: 8 }],
            helpers_smt2: "(define-fun rd ((m (Array (_ BitVec 8) (_ BitVec 8))) (i (_ BitVec 8))) (_ BitVec 8) (select m i))".into(),
            param_constraints_smt2: String::new(),
            precond_smt2: String::new(),
            spec_smt2: "(bvxor x #x0f)".into(),
            sketch_smt2: "(bvxor x k)".into(),
            seed_inputs: Vec::new(),
            max_rounds: 8,
            timeout_ms: 5_000,
            max_threads: 1,
        },
        &BTreeMap::from([("k".to_string(), ModelVal::BvHex("0x0f".to_string()))]),
        5_000,
        DEFAULT_CERT_MAX_BYTES,
    )
    .unwrap();
    assert!(matches!(c_uf_res.outcome, CertOutcome::Unsupported(_)));
}

#[test]
fn smt2_evbd_lowerer_covers_full_qfbv_operator_matrix_verified() {
    let mut checker = ExternalChecker::try_spawn();

    // Exercise every remaining SMT-LIB2 QF_BV operator in `Smt2EvbdLowerer` through
    // `certify_abduce_guard` (valid UNSAT tautology negations -> `always` / certified!)
    // and verify EVERY SINGLE ONE end-to-end with `evis-cert-check`!
    let identities = [
        (
            "signed_div_rem_and_smod",
            "(declare-const a (_ BitVec 8))(declare-const b (_ BitVec 8))",
            "(and (distinct b #x00) (distinct (bvadd (bvmul (bvsdiv a b) b) (bvsrem a b)) a))",
        ),
        (
            "smod_range",
            "(declare-const a (_ BitVec 8))(declare-const b (_ BitVec 8))",
            "(and (bvsgt b #x00) (or (bvslt (bvsmod a b) #x00) (bvsge (bvsmod a b) b)))",
        ),
        (
            "nand_nor_xnor_not_neg",
            "(declare-const x (_ BitVec 8))(declare-const y (_ BitVec 8))",
            "(or (distinct (bvnand x y) (bvnot (bvand x y))) (distinct (bvnor x y) (bvnot (bvor x y))) (distinct (bvxnor x y) (bvnot (bvxor x y))) (distinct (bvneg x) (bvadd (bvnot x) #x01)))",
        ),
        (
            "redor_redand_bvcomp",
            "(declare-const x (_ BitVec 8))(declare-const y (_ BitVec 8))",
            "(or (distinct (= (bvredor x) #b1) (distinct x #x00)) (distinct (= (bvredand x) #b1) (= x #xff)) (distinct (= (bvcomp x y) #b1) (= x y)))",
        ),
        (
            "rotates_repeat_sext_ashr_implies_xor",
            "(declare-const x (_ BitVec 8))(declare-const s (_ BitVec 8))",
            "(let ((r1 ((_ rotate_right 3) ((_ rotate_left 3) x))) (r2 (ext_rotate_right (ext_rotate_left x s) s)) (rep ((_ repeat 2) x)) (se ((_ sign_extend 8) x))) (not (and (= r1 x) (= r2 x) (= ((_ extract 7 0) rep) x) (= ((_ extract 15 8) rep) x) (= (bvashr se (_ bv8 16)) (ite (bvslt x #x00) #xffff #x0000)) (=> (bvsle x #x00) (not (bvsgt x #x00))) (not (xor (= x x) true)))))",
        ),
    ];

    for (label, base, bad) in identities {
        let ob = certify_abduce_guard(base, bad, "true", 5_000, DEFAULT_CERT_MAX_BYTES).unwrap();
        let cert = match ob.outcome {
            CertOutcome::Certified(art) => art.bytes,
            other => panic!("{label}: expected Certified, got {other:?}"),
        };
        if let Some(chk) = checker.as_mut() {
            chk.verify(&ob.evbd_slab, &cert)
                .unwrap_or_else(|e| panic!("{label}: evis-cert-check failed: {e}"));
        }
    }
}
