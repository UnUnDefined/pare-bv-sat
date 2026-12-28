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
        let path = std::env::var_os("EVIS_CERT_CHECK_BIN")
            .or_else(|| std::env::var_os("EVIS_CERT_CHECK"))
            .map(PathBuf::from)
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
    let alias = parse_json(&handle_request_json(r#"{"op":"ping"}"#, None)).unwrap();
    assert_eq!(alias, pong);
    for req in [r#"{"op":"solve"}"#, r#"{"cmd":"invalid","op":"ping"}"#] {
        let reply = parse_json(&handle_request_json(req, None)).unwrap();
        assert_eq!(reply.as_obj().unwrap()["ok"], Json::Bool(false));
    }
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
        "max_rounds": 1, "emit_cert": true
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
        r#"{{"cmd":"cegis_synth","params":[["M",64],["imm",8]],"inputs":[["x",8]],"spec_smt2":"{bitrev_spec}","sketch_smt2":"{gfni_sketch}","max_rounds":1,"timeout_ms":5000,"emit_cert":true}}"#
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

#[test]
fn binary_cert_framing_v1_end_to_end_serve_bin() {
    use pare_bv_sat::bindag::{
        EvbdBuilder, OP_BADD, OP_DISTINCT, REQ_FLAG_BIN_CERT_REPLY, REQ_FLAG_EMIT_CERT,
        REQ_FLAG_FRAIG, SORT_BOOL, SORT_BV, decode_base64, encode_base64,
    };
    use pare_bv_sat::lrat::{CERT_MAGIC, bytes_to_hex, sha256_bytes};
    use std::io::{BufRead, BufReader, Write};
    use std::process::{Command, Stdio};

    // 1. `ping` advertises Issue #6 capability flags; non-`--serve-bin` rejects `cert_framing="binary"`.
    let ping_json = parse_json(&handle_request_json(r#"{"cmd":"ping"}"#, None)).unwrap();
    let po = ping_json.as_obj().unwrap();
    assert_eq!(po.get("binary_cert_framing_v1"), Some(&Json::Bool(true)));
    assert_eq!(po.get("lrat_bve_trim_v1"), Some(&Json::Bool(true)));

    let err_json = parse_json(&handle_request_json(
        r#"{"cmd":"ping","cert_framing":"binary"}"#,
        None,
    ))
    .unwrap();
    assert_eq!(err_json.as_obj().unwrap().get("ok"), Some(&Json::Bool(false)));

    // Helper to read one `R <json_len> <n_blobs> <len0> ...\n<json><blobs>` frame from `--serve-bin`.
    fn read_bin_reply<R: BufRead>(r: &mut R) -> (Json, Vec<Vec<u8>>, usize) {
        let mut hdr = String::new();
        let n = r.read_line(&mut hdr).unwrap();
        assert!(n > 0, "unexpected EOF waiting for R frame");
        assert!(hdr.starts_with("R "), "expected 'R ' header, got: {hdr:?}");
        let parts: Vec<&str> = hdr.split_whitespace().collect();
        let json_len: usize = parts[1].parse().unwrap();
        let n_blobs: usize = parts[2].parse().unwrap();
        assert_eq!(parts.len(), 3 + n_blobs);
        let mut json_buf = vec![0u8; json_len];
        r.read_exact(&mut json_buf).unwrap();
        let mut blobs = Vec::with_capacity(n_blobs);
        let mut wire_bytes = hdr.len() + json_len;
        for i in 0..n_blobs {
            let blen: usize = parts[3 + i].parse().unwrap();
            let mut b = vec![0u8; blen];
            r.read_exact(&mut b).unwrap();
            wire_bytes += blen;
            blobs.push(b);
        }
        let j = parse_json(std::str::from_utf8(&json_buf).unwrap()).unwrap();
        (j, blobs, wire_bytes)
    }

    let bin = env!("CARGO_BIN_EXE_pare-bv-sat");
    let mut child = Command::new(bin)
        .args(["--serve-bin", "--threads", "1"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());

    // 2. `abduce_guard` with `cert_framing: "binary"` (2 blobs: cert + obligation_evbd)
    let guard_base = r#"{"cmd":"abduce_guard","smt2":"(declare-const x (_ BitVec 8))","bad":"(bvult (bvadd x #x05) x)","var":"x","mode":"ule","emit_cert":true,"cert_framing":"binary"}"#;
    writeln!(stdin, "{guard_base}").unwrap();
    stdin.flush().unwrap();
    let (gj, gblobs, g_wire) = read_bin_reply(&mut stdout);
    let go = gj.as_obj().unwrap();
    assert_eq!(go["ok"], Json::Bool(true));
    assert_eq!(go["cert_status"], Json::Str("certified".into()));
    assert_eq!(go["cert_framing"], Json::Str("binary".into()));
    assert!(!go.contains_key("cert_b64"));
    assert!(!go.contains_key("obligation_evbd_b64"));
    assert_eq!(gblobs.len(), 2);
    let g_cert_idx = go["cert_blob_index"].as_u64().unwrap() as usize;
    let g_evbd_idx = go["obligation_evbd_blob_index"].as_u64().unwrap() as usize;
    assert_eq!(&gblobs[g_cert_idx][0..8], CERT_MAGIC);
    assert_eq!(&gblobs[g_evbd_idx][0..4], b"EVBD");
    assert_eq!(
        bytes_to_hex(&sha256_bytes(&gblobs[g_cert_idx])),
        go["cert_sha256"].as_str().unwrap()
    );
    assert_eq!(
        bytes_to_hex(&sha256_bytes(&gblobs[g_evbd_idx])),
        go["obligation_evbd_sha256"].as_str().unwrap()
    );

    // Compare against base64 reply: exact bit-for-bit cert equality and strictly smaller wire bytes!
    let guard_b64_req = guard_base.replace(r#""cert_framing":"binary""#, r#""cert_framing":"base64""#);
    writeln!(stdin, "{guard_b64_req}").unwrap();
    stdin.flush().unwrap();
    let mut b64_line = String::new();
    stdout.read_line(&mut b64_line).unwrap();
    let gj_b64 = parse_json(&b64_line).unwrap();
    let go_b64 = gj_b64.as_obj().unwrap();
    assert_eq!(decode_base64(go_b64["cert_b64"].as_str().unwrap()).unwrap(), gblobs[g_cert_idx]);
    assert_eq!(
        decode_base64(go_b64["obligation_evbd_b64"].as_str().unwrap()).unwrap(),
        gblobs[g_evbd_idx]
    );
    assert!(
        g_wire < b64_line.len(),
        "expected binary wire ({g_wire}B) < base64 NDJSON ({}B)",
        b64_line.len()
    );

    // 3. `abduce_invariant` with `cert_framing: "binary"` (6 blobs: 3 obligations x 2 blobs)
    let inv_req = r##"{"cmd":"abduce_invariant","base_smt2":"(declare-const i (_ BitVec 8))(declare-const ii (_ BitVec 8))(declare-const n (_ BitVec 8))(assert (bvule n #x64))","init_smt2":"(= i #x00)","step_smt2":"(= ii (bvadd i #x01))","exit_smt2":"(bvuge i n)","bad_smt2":"(bvugt i n)","phi_vars":[["i","ii",8]],"candidate_preds":["(bvule i n)"],"emit_cert":true,"cert_framing":"binary"}"##;
    writeln!(stdin, "{inv_req}").unwrap();
    stdin.flush().unwrap();
    let (ij, iblobs, _) = read_bin_reply(&mut stdout);
    let io = ij.as_obj().unwrap();
    assert_eq!(io["ok"], Json::Bool(true));
    assert_eq!(io["status"], Json::Str("proved".into()));
    assert_eq!(io["cert_status"], Json::Str("certified".into()));
    assert_eq!(io["cert_framing"], Json::Str("binary".into()));
    assert_eq!(iblobs.len(), 6);
    let certs = io["certs"].as_obj().unwrap();
    for k in ["init", "inductive", "safety"] {
        let ob = certs[k].as_obj().unwrap();
        assert!(!ob.contains_key("cert_b64"));
        assert!(!ob.contains_key("obligation_evbd_b64"));
        let ci = ob["cert_blob_index"].as_u64().unwrap() as usize;
        let ei = ob["obligation_evbd_blob_index"].as_u64().unwrap() as usize;
        assert_eq!(&iblobs[ci][0..8], CERT_MAGIC);
        assert_eq!(&iblobs[ei][0..4], b"EVBD");
        assert_eq!(bytes_to_hex(&sha256_bytes(&iblobs[ci])), ob["cert_sha256"].as_str().unwrap());
        assert_eq!(
            bytes_to_hex(&sha256_bytes(&iblobs[ei])),
            ob["obligation_evbd_sha256"].as_str().unwrap()
        );
    }

    // 4. `cegis_synth` with `cert_framing: "binary"` (2 blobs)
    let cegis_req = r##"{"cmd":"cegis_synth","params":[["k",8]],"inputs":[["x",8]],"spec_smt2":"(bvadd x #x05)","sketch_smt2":"(bvadd x k)","emit_cert":true,"cert_framing":"binary"}"##;
    writeln!(stdin, "{cegis_req}").unwrap();
    stdin.flush().unwrap();
    let (cj, cblobs, _) = read_bin_reply(&mut stdout);
    let co = cj.as_obj().unwrap();
    assert_eq!(co["status"], Json::Str("sat".into()));
    assert_eq!(co["cert_status"], Json::Str("certified".into()));
    assert_eq!(cblobs.len(), 2);
    assert_eq!(
        bytes_to_hex(&sha256_bytes(&cblobs[co["cert_blob_index"].as_u64().unwrap() as usize])),
        co["cert_sha256"].as_str().unwrap()
    );

    // 5. `solve_bindag` JSON + Mode A `B ...` with `REQ_FLAG_BIN_CERT_REPLY` (1 blob each)
    let mut b = EvbdBuilder::new();
    let x = b.sym_bv("x", 16);
    let y = b.sym_bv("y", 16);
    let xy = b.binary(OP_BADD, SORT_BV, 16, x, y);
    let yx = b.binary(OP_BADD, SORT_BV, 16, y, x);
    let ne = b.binary(OP_DISTINCT, SORT_BOOL, 1, xy, yx);
    let slab = b.finish(&[ne]);

    let sb_req = format!(
        r#"{{"cmd":"solve_bindag","evbd_b64":"{}","emit_cert":true,"cert_framing":"binary","req_id":77}}"#,
        encode_base64(&slab)
    );
    writeln!(stdin, "{sb_req}").unwrap();
    stdin.flush().unwrap();
    let (sj, sblobs, _) = read_bin_reply(&mut stdout);
    let so = sj.as_obj().unwrap();
    assert_eq!(so["status"], Json::Str("unsat".into()));
    assert_eq!(so["req_id"], Json::Int(77));
    assert_eq!(sblobs.len(), 1);
    assert_eq!(bytes_to_hex(&sha256_bytes(&sblobs[0])), so["cert_sha256"].as_str().unwrap());

    let mode_a_flags = REQ_FLAG_FRAIG | REQ_FLAG_EMIT_CERT | REQ_FLAG_BIN_CERT_REPLY;
    write!(stdin, "B {} 5000 {:x} req_id=88\n", slab.len(), mode_a_flags).unwrap();
    stdin.write_all(&slab).unwrap();
    stdin.flush().unwrap();
    let (aj, ablobs, _) = read_bin_reply(&mut stdout);
    let ao = aj.as_obj().unwrap();
    assert_eq!(ao["status"], Json::Str("unsat".into()));
    assert_eq!(ao["req_id"], Json::Int(88));
    assert_eq!(ablobs.len(), 1);
    assert_eq!(ablobs[0], sblobs[0]);

    drop(stdin);
    let st = child.wait().unwrap();
    assert!(st.success(), "--serve-bin exited with {st}");
}

#[cfg(target_os = "linux")]
#[test]
fn binary_cert_framing_v1_mode_b_memfd_scm_rights() {
    use pare_bv_sat::bindag::{
        EvbdBuilder, OP_BADD, OP_DISTINCT, REQ_FLAG_EMIT_CERT, REQ_FLAG_FRAIG,
        REQ_FLAG_MEMFD_CERT_REPLY, SORT_BOOL, SORT_BV,
    };
    use pare_bv_sat::lrat::{CERT_MAGIC, bytes_to_hex, sha256_bytes};
    use std::ffi::{c_char, c_int, c_void};
    use std::io::{BufRead, BufReader, Write};
    use std::os::unix::process::CommandExt;
    use std::process::{Command, Stdio};

    const AF_UNIX: c_int = 1;
    const SOCK_STREAM: c_int = 1;
    const SOCK_CLOEXEC: c_int = 0o2000000;
    const SOL_SOCKET: c_int = 1;
    const SCM_RIGHTS: c_int = 1;
    const F_SETFD: c_int = 2;
    const MFD_CLOEXEC: u32 = 0x0001;
    const MSG_CMSG_CLOEXEC: c_int = 0x4000_0000;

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
        fn memfd_create(name: *const c_char, flags: u32) -> c_int;
        fn write(fd: c_int, buf: *const c_void, count: usize) -> isize;
        fn pread(fd: c_int, buf: *mut c_void, count: usize, offset: i64) -> isize;
        fn lseek(fd: c_int, offset: i64, whence: c_int) -> i64;
        fn sendmsg(sockfd: c_int, msg: *const MsgHdr, flags: c_int) -> isize;
        fn recvmsg(sockfd: c_int, msg: *mut MsgHdr, flags: c_int) -> isize;
        fn fcntl(fd: c_int, cmd: c_int, arg: c_int) -> c_int;
        fn close(fd: c_int) -> c_int;
    }

    let make_memfd = |bytes: &[u8]| -> c_int {
        let fd = unsafe { memfd_create(c"evbd_req".as_ptr(), MFD_CLOEXEC) };
        assert!(fd >= 0);
        let mut off = 0usize;
        while off < bytes.len() {
            let n = unsafe { write(fd, bytes[off..].as_ptr().cast(), bytes.len() - off) };
            assert!(n > 0);
            off += n as usize;
        }
        unsafe {
            lseek(fd, 0, 0);
        }
        fd
    };

    let send_evbd_req = |sock: c_int, fd: c_int, len: usize, flags: u32, req_id: u32| {
        let mut hdr = [0u8; 16];
        hdr[0..4].copy_from_slice(&(len as u32).to_le_bytes());
        hdr[4..8].copy_from_slice(&5000u32.to_le_bytes());
        hdr[8..12].copy_from_slice(&flags.to_le_bytes());
        hdr[12..16].copy_from_slice(&req_id.to_le_bytes());
        let mut iov = IoVec {
            iov_base: hdr.as_mut_ptr().cast(),
            iov_len: 16,
        };
        #[repr(C, align(8))]
        struct Ctrl([u8; 32]);
        let mut ctrl = Ctrl([0u8; 32]);
        unsafe {
            let cm = ctrl.0.as_mut_ptr() as *mut CMsgHdr;
            (*cm).cmsg_len = 20;
            (*cm).cmsg_level = SOL_SOCKET;
            (*cm).cmsg_type = SCM_RIGHTS;
            std::ptr::write_unaligned(ctrl.0.as_mut_ptr().add(16) as *mut c_int, fd);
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
        assert_eq!(unsafe { sendmsg(sock, &msg, 0) }, 16);
    };

    let recv_memfd_reply = |sock: c_int| -> (u32, Vec<u8>) {
        let mut hdr = [0u8; 16];
        let mut got = 0usize;
        let mut rfd: Option<c_int> = None;
        #[repr(C, align(8))]
        struct Ctrl([u8; 64]);
        while got < 16 {
            let mut iov = IoVec {
                iov_base: hdr[got..].as_mut_ptr().cast(),
                iov_len: 16 - got,
            };
            let mut ctrl = Ctrl([0u8; 64]);
            let mut msg = MsgHdr {
                msg_name: std::ptr::null_mut(),
                msg_namelen: 0,
                msg_iov: &mut iov,
                msg_iovlen: 1,
                msg_control: ctrl.0.as_mut_ptr().cast(),
                msg_controllen: ctrl.0.len(),
                msg_flags: 0,
            };
            let n = unsafe { recvmsg(sock, &mut msg, MSG_CMSG_CLOEXEC) };
            assert!(n > 0);
            got += n as usize;
            if msg.msg_controllen >= std::mem::size_of::<CMsgHdr>() {
                let cm = unsafe { &*(ctrl.0.as_ptr() as *const CMsgHdr) };
                if cm.cmsg_level == SOL_SOCKET && cm.cmsg_type == SCM_RIGHTS && rfd.is_none() {
                    rfd = Some(unsafe {
                        std::ptr::read_unaligned(ctrl.0.as_ptr().add(16) as *const c_int)
                    });
                }
            }
        }
        assert_eq!(&hdr[0..4], b"ECRT");
        let rid = u32::from_le_bytes(hdr[4..8].try_into().unwrap());
        let total = u64::from_le_bytes(hdr[8..16].try_into().unwrap()) as usize;
        let fd = rfd.expect("missing SCM_RIGHTS cert reply memfd");
        let mut buf = vec![0u8; total];
        let mut off = 0usize;
        while off < total {
            let n = unsafe { pread(fd, buf[off..].as_mut_ptr().cast(), total - off, off as i64) };
            assert!(n > 0);
            off += n as usize;
        }
        unsafe {
            close(fd);
        }
        (rid, buf)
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
        .stdin(Stdio::piped())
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
    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());

    // 1. Mode B EVBD request with `REQ_FLAG_MEMFD_CERT_REPLY` (zero-copy both directions!)
    let mut b = EvbdBuilder::new();
    let x = b.sym_bv("x", 16);
    let y = b.sym_bv("y", 16);
    let xy = b.binary(OP_BADD, SORT_BV, 16, x, y);
    let yx = b.binary(OP_BADD, SORT_BV, 16, y, x);
    let ne = b.binary(OP_DISTINCT, SORT_BOOL, 1, xy, yx);
    let slab = b.finish(&[ne]);
    let req_fd = make_memfd(&slab);
    send_evbd_req(
        parent_sock,
        req_fd,
        slab.len(),
        REQ_FLAG_FRAIG | REQ_FLAG_EMIT_CERT | REQ_FLAG_MEMFD_CERT_REPLY,
        555,
    );
    unsafe {
        close(req_fd);
    }
    let mut line = String::new();
    stdout.read_line(&mut line).unwrap();
    let j1 = parse_json(&line).unwrap();
    let o1 = j1.as_obj().unwrap();
    assert_eq!(o1["ok"], Json::Bool(true));
    assert_eq!(o1["req_id"], Json::Int(555));
    assert_eq!(o1["cert_framing"], Json::Str("memfd".into()));
    assert_eq!(o1["memfd_sent"], Json::Bool(true));
    assert!(!o1.contains_key("cert_b64"));
    let (rid1, buf1) = recv_memfd_reply(parent_sock);
    assert_eq!(rid1, 555);
    assert_eq!(&buf1[0..8], CERT_MAGIC);
    assert_eq!(bytes_to_hex(&sha256_bytes(&buf1)), o1["cert_sha256"].as_str().unwrap());

    // 2. Discovery JSON `abduce_invariant` with `"cert_framing": "memfd"` (6 blobs packed into 1 memfd!)
    let inv_req = r##"{"cmd":"abduce_invariant","req_id":777,"base_smt2":"(declare-const i (_ BitVec 8))(declare-const ii (_ BitVec 8))(declare-const n (_ BitVec 8))(assert (bvule n #x64))","init_smt2":"(= i #x00)","step_smt2":"(= ii (bvadd i #x01))","exit_smt2":"(bvuge i n)","bad_smt2":"(bvugt i n)","phi_vars":[["i","ii",8]],"candidate_preds":["(bvule i n)"],"emit_cert":true,"cert_framing":"memfd"}"##;
    writeln!(stdin, "{inv_req}").unwrap();
    stdin.flush().unwrap();
    line.clear();
    stdout.read_line(&mut line).unwrap();
    let j2 = parse_json(&line).unwrap();
    let o2 = j2.as_obj().unwrap();
    assert_eq!(o2["cert_status"], Json::Str("certified".into()));
    assert_eq!(o2["cert_framing"], Json::Str("memfd".into()));
    assert_eq!(o2["memfd_sent"], Json::Bool(true));
    let (rid2, buf2) = recv_memfd_reply(parent_sock);
    assert_eq!(rid2, 777);
    let bmeta = o2["binary_blobs"].as_array().unwrap();
    assert_eq!(bmeta.len(), 6);
    let certs = o2["certs"].as_obj().unwrap();
    for k in ["init", "inductive", "safety"] {
        let ob = certs[k].as_obj().unwrap();
        let ci = ob["cert_blob_index"].as_u64().unwrap() as usize;
        let ei = ob["obligation_evbd_blob_index"].as_u64().unwrap() as usize;
        let c_off = bmeta[ci].as_obj().unwrap()["offset"].as_u64().unwrap() as usize;
        let c_len = bmeta[ci].as_obj().unwrap()["bytes"].as_u64().unwrap() as usize;
        let e_off = bmeta[ei].as_obj().unwrap()["offset"].as_u64().unwrap() as usize;
        let e_len = bmeta[ei].as_obj().unwrap()["bytes"].as_u64().unwrap() as usize;
        let c_slice = &buf2[c_off..c_off + c_len];
        let e_slice = &buf2[e_off..e_off + e_len];
        assert_eq!(&c_slice[0..8], CERT_MAGIC);
        assert_eq!(&e_slice[0..4], b"EVBD");
        assert_eq!(bytes_to_hex(&sha256_bytes(c_slice)), ob["cert_sha256"].as_str().unwrap());
        assert_eq!(
            bytes_to_hex(&sha256_bytes(e_slice)),
            ob["obligation_evbd_sha256"].as_str().unwrap()
        );
    }

    drop(stdin);
    unsafe {
        close(parent_sock);
    }
    let st = child.wait().unwrap();
    assert!(st.success(), "--serve-bin --sock-fd exited with {st}");
}


#[test]
fn certified_input_tree_checks_all_leaves_and_falls_back_on_sat_or_budget() {
    use pare_bv_sat::bindag::*;
    use pare_bv_sat::bv_cert::solve_evbd_certified;
    use pare_bv_sat::sat::SolveStatus;
    use pare_bv_sat::smt2_parser::CutPlanOptions;

    // Make a large circuit with few inputs. The carry-free identity holds
    // everywhere. Its mutant has a unique model at the very last leaf.
    let build = |width: u16, mutant: bool| {
        let mut b = EvbdBuilder::new();
        let x = b.sym_bv("x", width);
        let z = b.unary(OP_ZERO_EXT, SORT_BV, 64, x, 64 - u32::from(width));
        let k = b.bv_u64(0x9e37_79b9_7f4a_7c15, 64);
        let a = b.binary(OP_BMUL, SORT_BV, 64, z, k);
        let y = b.binary(OP_BMUL, SORT_BV, 64, a, k);
        let p = b.binary(OP_BXOR, SORT_BV, 64, a, y);
        let g = b.binary(OP_BAND, SORT_BV, 64, a, y);
        let one = b.bv_u64(1, 64);
        let carries = b.binary(OP_BSHL, SORT_BV, 64, g, one);
        let lhs = b.binary(OP_BADD, SORT_BV, 64, p, carries);
        let rhs = b.binary(OP_BADD, SORT_BV, 64, a, y);
        let mut bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, rhs);
        if mutant {
            let last = b.bv_u64((1 << width) - 1, width);
            let hit = b.binary(OP_EQ, SORT_BOOL, 1, x, last);
            bad = b.binary(OP_OR, SORT_BOOL, 1, bad, hit);
        }
        b.finish(&[bad])
    };
    let solve = |slab: &[u8], budget| {
        solve_evbd_certified(slab, 15_000, true, false, false, 1, CutPlanOptions::default(), budget)
            .unwrap()
    };
    let mut checker = ExternalChecker::try_spawn();
    for width in [4, 5, 8] {
        let slab = build(width, false);
        let result = solve(&slab, DEFAULT_CERT_MAX_BYTES);
        assert_eq!(result.solve.status, SolveStatus::Unsat);
        let CertOutcome::Certified(art) = result.cert else { panic!("missing tree proof") };
        assert!(art.num_vars >= 4_000);
        // One clause per leaf, then resolve the roots of the 32-leaf batches.
        let leaves = 1u64 << width;
        let additions = leaves + leaves.div_ceil(32) - 1;
        // The final trimming pass may also batch deletions.
        assert!((additions..=additions + additions / 32).contains(&art.num_steps));
        if let Some(chk) = checker.as_mut() {
            chk.verify(&slab, &art.bytes).unwrap();
            assert!(chk.verify(&build(width, true), &art.bytes).is_err());
        }
    }
    let sat = solve(&build(8, true), DEFAULT_CERT_MAX_BYTES);
    assert_eq!(sat.solve.status, SolveStatus::Sat);
    assert!(matches!(sat.cert, CertOutcome::NotApplicable));
    assert_eq!(sat.solve.model["x"], ModelVal::BvHex("0xff".into()));

    let capped = solve(&build(4, false), CERT_HEADER_SIZE);
    assert_eq!(capped.solve.status, SolveStatus::Unsat);
    assert!(matches!(capped.cert, CertOutcome::BudgetExceeded(_)));
}

#[test]
fn certified_root_and_conflict_traces_only_needed_original_clauses() {
    use pare_bv_sat::bindag::*;
    use pare_bv_sat::bv_cert::solve_evbd_certified;
    use pare_bv_sat::sat::SolveStatus;
    use pare_bv_sat::smt2_parser::CutPlanOptions;

    let mut b = EvbdBuilder::new();
    let x = b.sym_bool("x");
    let y = b.sym_bool("y");
    let z = b.sym_bool("z");
    let xy = b.binary(OP_AND, SORT_BOOL, 1, x, y);
    let no_xy = b.unary(OP_NOT, SORT_BOOL, 1, xy, 0);
    let xz = b.binary(OP_AND, SORT_BOOL, 1, x, z);
    let no_x = b.unary(OP_NOT, SORT_BOOL, 1, x, 0);
    let solve = |slab: &[u8]| {
        solve_evbd_certified(
            slab, 5000, true, false, false, 1, CutPlanOptions::default(), DEFAULT_CERT_MAX_BYTES,
        )
        .unwrap()
    };
    let mut checker = ExternalChecker::try_spawn();
    for roots in [vec![no_xy, xz, xz, y], vec![no_x, xz]] {
        let slab = b.finish(&roots);
        let result = solve(&slab);
        assert_eq!(result.solve.status, SolveStatus::Unsat);
        let CertOutcome::Certified(art) = result.cert else { panic!("expected a root proof") };
        assert_eq!(art.num_steps, 1);
        // All IDs fit in one byte. The redundant z and repeated xz are unnecessary.
        assert_eq!(art.bytes.len(), CERT_HEADER_SIZE + 4 + if roots.len() == 4 { 5 } else { 3 });
        if let Some(chk) = checker.as_mut() {
            chk.verify(&slab, &art.bytes).unwrap();
        }
    }
    let model = solve(&b.finish(&[no_xy, xz]));
    assert_eq!(model.solve.status, SolveStatus::Sat);
    assert!(matches!(model.cert, CertOutcome::NotApplicable));
}

#[test]
fn certified_shift_guard_needs_both_the_overflow_and_in_range_proofs() {
    use pare_bv_sat::bindag::*;
    use pare_bv_sat::bv_cert::solve_evbd_certified;
    use pare_bv_sat::sat::SolveStatus;
    use pare_bv_sat::smt2_parser::CutPlanOptions;

    // The overflow branch forces all arithmetic inputs to zero. The low
    // six bits suffice on the other branch only with the proved guard.
    let mut b = EvbdBuilder::new();
    let s = b.sym_bv("s", 64);
    let one = b.bv_u64(1, 64);
    let hot = b.binary(OP_BSHL, SORT_BV, 64, one, s);
    let k = b.bv_u64(0x9e37_79b9_7f4a_7c15, 64);
    let a = b.binary(OP_BMUL, SORT_BV, 64, hot, k);
    let y = b.binary(OP_BMUL, SORT_BV, 64, a, k);
    let p = b.binary(OP_BXOR, SORT_BV, 64, a, y);
    let g = b.binary(OP_BAND, SORT_BV, 64, a, y);
    let carry = b.binary(OP_BSHL, SORT_BV, 64, g, one);
    let lhs = b.binary(OP_BADD, SORT_BV, 64, p, carry);
    let rhs = b.binary(OP_BADD, SORT_BV, 64, a, y);
    let bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, rhs);
    let slab = b.finish(&[bad]);
    let solve = |slab: &[u8]| {
        solve_evbd_certified(
            slab, 15000, true, false, false, 1, CutPlanOptions::default(), DEFAULT_CERT_MAX_BYTES,
        )
        .unwrap()
    };
    let result = solve(&slab);
    let CertOutcome::Certified(art) = result.cert else { panic!("missing shift proof") };
    assert_eq!(art.num_steps, 1 + 64 + 1);
    if let Some(mut checker) = ExternalChecker::try_spawn() {
        checker.verify(&slab, &art.bytes).unwrap();
    }
    for shift in [63, 64] {
        let value = b.bv_u64(shift, 64);
        let hit = b.binary(OP_EQ, SORT_BOOL, 1, s, value);
        let mutant = b.binary(OP_OR, SORT_BOOL, 1, bad, hit);
        let model = solve(&b.finish(&[mutant]));
        assert_eq!(model.solve.status, SolveStatus::Sat);
        assert!(matches!(model.cert, CertOutcome::NotApplicable));
    }
}

#[test]
fn certified_reassociated_xor_chains_share_parity_proofs() {
    use pare_bv_sat::bindag::*;
    use pare_bv_sat::bv_cert::solve_evbd_certified;
    use pare_bv_sat::sat::SolveStatus;
    use pare_bv_sat::smt2_parser::CutPlanOptions;
    let mut b = EvbdBuilder::new();
    let s = b.sym_bv("s", 64);
    let one = b.bv_u64(1, 64);
    let a = b.binary(OP_BSHL, SORT_BV, 64, one, s);
    let y = b.unary(OP_ROTATE_LEFT, SORT_BV, 64, a, 7);
    let z = b.unary(OP_ROTATE_LEFT, SORT_BV, 64, a, 19);
    let ay = b.binary(OP_BXOR, SORT_BV, 64, a, y);
    let yz = b.binary(OP_BXOR, SORT_BV, 64, y, z);
    let mut lhs = b.binary(OP_BXOR, SORT_BV, 64, ay, z);
    let mut rhs = b.binary(OP_BXOR, SORT_BV, 64, a, yz);
    for _ in 0..40 {
        for side in [&mut lhs, &mut rhs] {
            let rotated = b.unary(OP_ROTATE_LEFT, SORT_BV, 64, *side, 1);
            *side = b.binary(OP_BXOR, SORT_BV, 64, *side, rotated);
        }
    }
    let bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, rhs);
    let slab = b.finish(&[bad]);
    let solve = |s: &[u8], cap| {
        solve_evbd_certified(s, 15000, true, false, false, 1, CutPlanOptions::default(), cap).unwrap()
    };
    let result = solve(&slab, DEFAULT_CERT_MAX_BYTES);
    let CertOutcome::Certified(art) = result.cert else { panic!("expected parity proof") };
    assert!(art.num_steps > 4_000 && art.bytes.len() < 400_000);
    if let Some(mut checker) = ExternalChecker::try_spawn() {
        checker.verify(&slab, &art.bytes).unwrap();
    }
    assert!(matches!(solve(&slab, CERT_HEADER_SIZE).cert, CertOutcome::BudgetExceeded(_)));
    let flipped = b.binary(OP_BXOR, SORT_BV, 64, rhs, a);
    let mutant = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, flipped);
    let sat = solve(&b.finish(&[mutant]), DEFAULT_CERT_MAX_BYTES);
    assert_eq!(sat.solve.status, SolveStatus::Sat);
    assert!(matches!(sat.cert, CertOutcome::NotApplicable));
}

#[test]
fn certified_mux_xor_lifting_handles_swapped_operands_and_rejects_mutants() {
    use pare_bv_sat::bindag::*;
    use pare_bv_sat::bv_cert::solve_evbd_certified;
    use pare_bv_sat::sat::SolveStatus;
    use pare_bv_sat::smt2_parser::CutPlanOptions;

    let mut b = EvbdBuilder::new();
    let low = b.sym_bool("low");
    let high = b.sym_bool("high");
    let mut rows = Vec::new();
    for i in 0..4 {
        let mut x = b.sym_bv(&format!("x{i}"), 8);
        let mut y = b.sym_bv(&format!("y{i}"), 8);
        if i % 2 != 0 {
            std::mem::swap(&mut x, &mut y);
        }
        rows.push([x, y, b.binary(OP_BXOR, SORT_BV, 8, x, y)]);
    }
    for sel in [low, high] {
        rows = rows.chunks_exact(2).map(|pair| {
            std::array::from_fn(|j| b.nary(OP_ITE, SORT_BV, 8, 0, &[sel, pair[0][j], pair[1][j]]))
        }).collect();
    }
    let [x, y, z] = rows[0];
    let xy = b.binary(OP_BXOR, SORT_BV, 8, x, y);
    let bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, xy, z);
    let slab = b.finish(&[bad]);
    let solve = |s: &[u8]| {
        solve_evbd_certified(
            s, 5000, true, false, false, 1, CutPlanOptions::default(), DEFAULT_CERT_MAX_BYTES,
        ).unwrap()
    };
    let result = solve(&slab);
    assert_eq!(result.solve.fraig_sat_checks, 0);
    let CertOutcome::Certified(art) = result.cert else { panic!("expected mux proof") };
    let capped = solve_evbd_certified(
        &slab, 5000, true, false, false, 1, CutPlanOptions::default(), art.bytes.len(),
    ).unwrap();
    let CertOutcome::Certified(tight) = capped.cert else { panic!("overcounted mux lemmas") };
    assert_eq!(tight.bytes, art.bytes);
    if let Some(mut checker) = ExternalChecker::try_spawn() {
        checker.verify(&slab, &art.bytes).unwrap();
    }
    let hit = b.binary(OP_DISTINCT, SORT_BOOL, 1, x, z);
    let mutant = b.binary(OP_OR, SORT_BOOL, 1, bad, hit);
    assert_eq!(solve(&b.finish(&[mutant])).solve.status, SolveStatus::Sat);
}

#[test]
fn certified_shift_work_estimate_is_not_a_minimum_proof_size() {
    use pare_bv_sat::bindag::*;
    use pare_bv_sat::bv_cert::solve_evbd_certified;
    use pare_bv_sat::smt2_parser::CutPlanOptions;

    // The wide intermediate stays in the canonical clause numbering, but
    // its gates drop out of the proof when the result is masked to zero.
    let mut b = EvbdBuilder::new();
    let s = b.sym_bv("s", 64);
    let one = b.bv_u64(1, 64);
    let hot = b.binary(OP_BSHL, SORT_BV, 64, one, s);
    let wide = b.binary(OP_BMUL, SORT_BV, 64, hot, s);
    let zero = b.bv_u64(0, 64);
    let dead = b.binary(OP_BAND, SORT_BV, 64, wide, zero);
    let x = b.binary(OP_BOR, SORT_BV, 64, hot, dead);
    let y = b.unary(OP_ROTATE_LEFT, SORT_BV, 64, hot, 7);
    let either = b.binary(OP_BXOR, SORT_BV, 64, x, y);
    let both = b.binary(OP_BAND, SORT_BV, 64, x, y);
    let carry = b.binary(OP_BSHL, SORT_BV, 64, both, one);
    let lhs = b.binary(OP_BADD, SORT_BV, 64, either, carry);
    let rhs = b.binary(OP_BADD, SORT_BV, 64, x, y);
    let bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, rhs);
    let slab = b.finish(&[bad]);
    let solve = |cap| {
        solve_evbd_certified(&slab, 5000, false, false, false, 1, CutPlanOptions::default(), cap)
            .unwrap()
    };
    let CertOutcome::Certified(full) = solve(DEFAULT_CERT_MAX_BYTES).cert else { panic!() };
    let cap = full.num_vars as usize * 32;
    assert!(full.bytes.len() <= cap);
    let CertOutcome::Certified(tight) = solve(cap).cert else { panic!() };
    assert_eq!(tight.bytes, full.bytes);
    if let Some(mut checker) = ExternalChecker::try_spawn() {
        checker.verify(&slab, &tight.bytes).unwrap();
    }
}

#[test]
fn certified_three_operand_adders_and_carry_save() {
    use pare_bv_sat::bindag::*;
    use pare_bv_sat::bv_cert::solve_evbd_certified;
    use pare_bv_sat::sat::SolveStatus;
    use pare_bv_sat::smt2_parser::CutPlanOptions;

    let mut checker = ExternalChecker::try_spawn();
    for width in [8, 32, 64] {
        let mut b = EvbdBuilder::new();
        let x = b.sym_bv("x", width);
        let y = b.sym_bv("y", width);
        let z = b.sym_bv("z", width);
        let sum = b.binary(OP_BADD, SORT_BV, width, x, y);
        let lhs = b.binary(OP_BADD, SORT_BV, width, sum, z);
        let yz = b.binary(OP_BADD, SORT_BV, width, y, z);
        let rhs = b.binary(OP_BADD, SORT_BV, width, x, yz);

        let parity = b.binary(OP_BXOR, SORT_BV, width, x, y);
        let low = b.binary(OP_BXOR, SORT_BV, width, parity, z);
        let generate = b.binary(OP_BAND, SORT_BV, width, x, y);
        let propagate = b.binary(OP_BAND, SORT_BV, width, parity, z);
        let majority = b.binary(OP_BOR, SORT_BV, width, generate, propagate);
        let one = b.bv_u64(1, width);
        let high = b.binary(OP_BSHL, SORT_BV, width, majority, one);
        let saved = b.binary(OP_BADD, SORT_BV, width, low, high);
        let parity2 = b.binary(OP_BXOR, SORT_BV, width, z, y);
        let generate2 = b.binary(OP_BAND, SORT_BV, width, z, y);
        let propagate2 = b.binary(OP_BAND, SORT_BV, width, parity2, x);
        let majority2 = b.binary(OP_BOR, SORT_BV, width, generate2, propagate2);

        let solve = |slab: &[u8], cap| {
            solve_evbd_certified(
                slab,
                5000,
                true,
                false,
                false,
                1,
                CutPlanOptions::default(),
                cap,
            )
            .unwrap()
        };
        for (left, right) in [(lhs, rhs), (lhs, saved), (majority, majority2)] {
            let diff = b.binary(OP_DISTINCT, SORT_BOOL, 1, left, right);
            let slab = b.finish(&[diff]);
            let res = solve(&slab, DEFAULT_CERT_MAX_BYTES);
            assert_eq!(res.solve.status, SolveStatus::Unsat);
            let CertOutcome::Certified(art) = res.cert else {
                panic!("missing adder proof")
            };
            if let Some(ref mut checker) = checker {
                checker.verify(&slab, &art.bytes).unwrap();
            }
            if width == 8 {
                assert!(matches!(
                    solve(&slab, CERT_HEADER_SIZE).cert,
                    CertOutcome::BudgetExceeded(_)
                ));
            }
        }
        // A one-sided polarity change preserves the shape of the circuits.
        // It must fall back to model-producing search.
        let wrong = b.binary(OP_BXOR, SORT_BV, width, rhs, one);
        let diff = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, wrong);
        let res = solve(&b.finish(&[diff]), DEFAULT_CERT_MAX_BYTES);
        assert_eq!(res.solve.status, SolveStatus::Sat);
        assert!(matches!(res.cert, CertOutcome::NotApplicable));
        assert_eq!(res.solve.model.len(), 3);
    }
}

#[test]
fn certified_constant_offset_multiplication_replays_and_rejects_mutants() {
    use pare_bv_sat::bindag::*;
    use pare_bv_sat::bv_cert::solve_evbd_certified;
    use pare_bv_sat::sat::SolveStatus;
    use pare_bv_sat::smt2_parser::CutPlanOptions;

    let mut checker = ExternalChecker::try_spawn();
    for (w, k) in [(7, 5), (8, 3)] {
        let mut b = EvbdBuilder::new();
        // Reverse declarations so the solver cannot assume the first word is a.
        let y = b.sym_bv("y", w);
        let x = b.sym_bv("x", w);
        let c = b.bv_u64(k, w);
        let offset = b.binary(OP_BADD, SORT_BV, w, c, y);
        let lhs = b.binary(OP_BMUL, SORT_BV, w, x, offset);
        let xy = b.binary(OP_BMUL, SORT_BV, w, x, y);
        for m in [k, k + 1] {
            let d = b.bv_u64(m, w);
            let xd = b.binary(OP_BMUL, SORT_BV, w, x, d);
            let rhs = b.binary(OP_BADD, SORT_BV, w, xd, xy);
            let eq = b.binary(OP_EQ, SORT_BOOL, 1, rhs, lhs);
            let bad = b.unary(OP_NOT, SORT_BOOL, 1, eq, 0);
            let slab = b.finish(&[bad]);
            let result = solve_evbd_certified(
                &slab,
                10_000,
                true,
                false,
                false,
                1,
                CutPlanOptions::default(),
                DEFAULT_CERT_MAX_BYTES,
            )
            .unwrap();
            if m == k {
                assert_eq!(result.solve.status, SolveStatus::Unsat);
                let CertOutcome::Certified(art) = result.cert else {
                    panic!("missing multiplication proof")
                };
                if let Some(ref mut ck) = checker {
                    ck.verify(&slab, &art.bytes).unwrap();
                }
            } else {
                assert_eq!(result.solve.status, SolveStatus::Sat);
                assert!(matches!(result.cert, CertOutcome::NotApplicable));
                let ModelVal::BvHex(x) = &result.solve.model["x"] else {
                    panic!("missing multiplicand")
                };
                assert!(x.chars().any(|c| matches!(c,'1'..='9'|'a'..='f'|'A'..='F')));
            }
        }
    }
}

#[test]
fn certified_sparse_xor_prefix_excludes_only_proved_selectors() {
    use pare_bv_sat::bindag::*;
    use pare_bv_sat::bv_cert::solve_evbd_certified;
    use pare_bv_sat::sat::SolveStatus;
    use pare_bv_sat::smt2_parser::CutPlanOptions;

    // Two incompatible pairings of the same four decoder outputs feed
    // a long shared recurrence. The other 60 inputs remain unrestricted.
    let mut b = EvbdBuilder::new();
    let s = b.sym_bv("s", 64);
    let one = b.bv_u64(1, 64);
    let hot = b.binary(OP_BSHL, SORT_BV, 64, one, s);
    let [a, c, d, e] = [0, 1, 2, 3].map(|k| {
        let rotated = b.unary(OP_ROTATE_RIGHT, SORT_BV, 64, hot, k);
        b.binary(OP_BAND, SORT_BV, 64, rotated, one)
    });
    let ac = b.binary(OP_BXOR, SORT_BV, 64, a, c);
    let de = b.binary(OP_BXOR, SORT_BV, 64, d, e);
    let ad = b.binary(OP_BXOR, SORT_BV, 64, a, d);
    let ce = b.binary(OP_BXOR, SORT_BV, 64, c, e);
    let mut lhs = b.binary(OP_BXOR, SORT_BV, 64, ac, de);
    let mut rhs = b.binary(OP_BXOR, SORT_BV, 64, ad, ce);
    for side in [&mut lhs, &mut rhs] {
        *side = b.binary(OP_BXOR, SORT_BV, 64, *side, hot);
        for k in 1..=48 {
            let y = b.unary(OP_ROTATE_LEFT, SORT_BV, 64, *side, k);
            *side = b.binary(OP_BXOR, SORT_BV, 64, *side, y);
        }
    }
    let bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, rhs);
    let slab = b.finish(&[bad]);
    let solve = |input: &[u8], cap| {
        solve_evbd_certified(input, 5000, true, false, false, 1, CutPlanOptions::default(), cap)
            .unwrap()
    };
    let result = solve(&slab, DEFAULT_CERT_MAX_BYTES);
    let CertOutcome::Certified(art) = result.cert else { panic!("missing XOR proof") };
    assert!(art.num_steps > 4_000, "unexpected tree fallback: {}", art.num_steps);
    let CertOutcome::Certified(tight) = solve(&slab, art.bytes.len()).cert else { panic!() };
    assert_eq!(art.bytes, tight.bytes);
    if let Some(mut checker) = ExternalChecker::try_spawn() {
        checker.verify(&slab, &art.bytes).unwrap();
    }
    let changed = b.binary(OP_BXOR, SORT_BV, 64, rhs, e);
    let mutant = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, changed);
    let model = solve(&b.finish(&[mutant]), DEFAULT_CERT_MAX_BYTES);
    assert_eq!(model.solve.status, SolveStatus::Sat);
    assert!(matches!(model.cert, CertOutcome::NotApplicable));
}

#[test]
fn certified_simd_lanes_preserve_aliases_and_reject_one_bad_bit() {
    use pare_bv_sat::bindag::*;
    use pare_bv_sat::bv_cert::solve_evbd_certified;
    use pare_bv_sat::sat::SolveStatus;
    use pare_bv_sat::smt2_parser::CutPlanOptions;

    let mut checker = ExternalChecker::try_spawn();
    for width in [8, 16, 32, 64, 256] {
        let mut b = EvbdBuilder::new();
        let x = b.sym_bv("x", width);
        let y = b.sym_bv("y", width);
        let z = b.sym_bv("z", width);
        let xy = b.binary(OP_BXOR, SORT_BV, width, x, y);
        let yz = b.binary(OP_BXOR, SORT_BV, width, y, z);
        let lhs = b.binary(OP_BXOR, SORT_BV, width, xy, z);
        let rhs = b.binary(OP_BXOR, SORT_BV, width, x, yz);
        let bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, rhs);
        let slab = b.finish(&[bad]);
        let solve = |slab: &[u8], cap| {
            solve_evbd_certified(
                slab,
                5000,
                true,
                false,
                false,
                1,
                CutPlanOptions::default(),
                cap,
            )
            .unwrap()
        };
        let result = solve(&slab, DEFAULT_CERT_MAX_BYTES);
        let CertOutcome::Certified(art) = result.cert else {
            panic!("missing SIMD proof")
        };
        assert_eq!(result.solve.status, SolveStatus::Unsat);
        // All lanes replay one template. Only the final root step is shared.
        assert!(art.num_steps > u64::from(width));
        assert_eq!((art.num_steps - 1) % u64::from(width), 0);
        if let Some(chk) = checker.as_mut() {
            chk.verify(&slab, &art.bytes).unwrap();
        }
        let one = b.bv_u64(1, width);
        let changed = b.binary(OP_BXOR, SORT_BV, width, rhs, one);
        let bug = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, changed);
        let mutant = solve(&b.finish(&[bug]), DEFAULT_CERT_MAX_BYTES);
        assert_eq!(mutant.solve.status, SolveStatus::Sat);
        assert!(matches!(mutant.cert, CertOutcome::NotApplicable));
    }
}

#[test]
fn certified_x86_bit_manipulation_sketches() {
    let mut checker = ExternalChecker::try_spawn();
    // A constant mask selects alternating bits for PDEP/PEXT. Keep the
    // direct bit placements in the spec independent of the shift network.
    // Independent bit counts for the SWAR and bit-scan sketches.
    let pop = |arg: &str| {
        let bits = (0..8)
            .map(|i| format!("((_ zero_extend 7) ((_ extract {i} {i}) {arg}))"))
            .collect::<Vec<_>>()
            .join(" ");
        format!("(bvadd {bits})")
    };
    let scan = |reverse: bool| {
        (0..8).rev().fold("#x08".to_owned(), |tail, i| {
            let j = if reverse { 7 - i } else { i };
            format!("(ite (= ((_ extract {j} {j}) x) #b1) (_ bv{i} 8) {tail})")
        })
    };
    let pop_spec = pop("x");
    let tzcnt = scan(false);
    let lzcnt = scan(true);
    let below = pop("(bvand (bvnot x) (bvsub x k))");
    let above = format!(
        "(let ((a (bvor x (bvlshr x k)))) (let ((b (bvor a (bvlshr a #x02)))) {}))",
        pop("(bvnot (bvor b (bvlshr b #x04)))")
    );
    let cases = [
        ("tzcnt", tzcnt.as_str(), below.as_str()),
        ("lzcnt", lzcnt.as_str(), above.as_str()),
        (
            "popcnt",
            pop_spec.as_str(),
            "(let ((a (bvsub x (bvand (bvlshr x #x01) k)))) (let ((b (bvadd (bvand a #x33) (bvand (bvlshr a #x02) #x33)))) (bvand (bvadd b (bvlshr b #x04)) #x0f)))",
        ),
        (
            "pext",
            "(concat #x0 ((_ extract 6 6) x) ((_ extract 4 4) x) ((_ extract 2 2) x) ((_ extract 0 0) x))",
            "(let ((a (bvand x k))) (let ((b (bvand (bvor a (bvlshr a #x01)) #x33))) (bvand (bvor b (bvlshr b #x02)) #x0f)))",
        ),
        (
            "pdep",
            "(concat #b0 ((_ extract 3 3) x) #b0 ((_ extract 2 2) x) #b0 ((_ extract 1 1) x) #b0 ((_ extract 0 0) x))",
            "(bvand k (bvor #xaa (bvand x #x01) (bvshl (bvand x #x02) #x01) (bvshl (bvand x #x04) #x02) (bvshl (bvand x #x08) #x03)))",
        ),
        (
            "blsi",
            "(bvand x (bvneg x))",
            "(bvand x (bvadd (bvnot x) k))",
        ),
        ("blsr", "(bvand x (bvsub x #x01))", "(bvand x (bvadd x k))"),
        (
            "rol",
            "((_ rotate_left 3) x)",
            "(bvor (bvshl x k) (bvlshr x (bvsub #x08 k)))",
        ),
        (
            "ror",
            "((_ rotate_right 5) x)",
            "(bvor (bvlshr x k) (bvshl x (bvsub #x08 k)))",
        ),
        (
            "sign_extend",
            "((_ sign_extend 4) ((_ extract 3 0) x))",
            "(bvashr (bvshl x k) k)",
        ),
        (
            "clamp",
            "(ite (bvslt x #x00) #x00 x)",
            "(bvand x (bvnot (bvashr x k)))",
        ),
    ];
    for (name, spec, sketch) in cases {
        let req = format!(
            r#"{{"cmd":"cegis_synth","params":[["k",8]],"inputs":[["x",8]],"spec_smt2":"{spec}","sketch_smt2":"{sketch}","timeout_ms":5000,"emit_cert":true}}"#
        );
        let resp = parse_json(&handle_request_json(&req, None)).unwrap();
        let o = resp.as_obj().unwrap();
        assert_eq!(o["status"], Json::Str("sat".into()), "{name}: {o:?}");
        assert_certified_obligation(o, &mut checker, name);
    }
}

#[test]
fn dense_decoder_parity_cuts_preserve_cancellation_and_the_last_selector() {
    use pare_bv_sat::bindag::*;
    use pare_bv_sat::bv_cert::solve_evbd_certified;
    use pare_bv_sat::sat::SolveStatus;
    use pare_bv_sat::smt2_parser::CutPlanOptions;

    let mut b = EvbdBuilder::new();
    let s = b.sym_bv("s", 256);
    let one = b.bv_u64(1, 256);
    let hot = b.binary(OP_BSHL, SORT_BV, 256, one, s);
    let taps: Vec<_> = (0..249)
        .map(|i| b.unary(OP_EXTRACT, SORT_BV, 8, hot, ((i + 7) << 16) | i))
        .collect();
    let mut sum = |order: &[usize]| {
        order
            .iter()
            .map(|&i| taps[i])
            .reduce(|x, y| b.binary(OP_BXOR, SORT_BV, 8, x, y))
            .unwrap()
    };
    let lhs = sum(&(0..249).collect::<Vec<_>>());
    let mut order: Vec<_> = (0..249).map(|i| (17 * i) % 249).collect();
    order.extend([17, 91, 17, 91]);
    let rhs = sum(&order);
    let bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, rhs);
    let slab = b.finish(&[bad]);
    let solve = |slab: &[u8], cap| {
        solve_evbd_certified(
            slab,
            5000,
            true,
            false,
            false,
            1,
            CutPlanOptions::default(),
            cap,
        )
        .unwrap()
    };
    let result = solve(&slab, DEFAULT_CERT_MAX_BYTES);
    let CertOutcome::Certified(art) = result.cert else {
        panic!("missing parity proof")
    };
    assert!(art.num_steps > 264);
    assert_eq!((art.num_steps - 264) % 16, 0);
    let CertOutcome::Certified(tight) = solve(&slab, art.bytes.len()).cert else {
        panic!()
    };
    assert_eq!(art.bytes, tight.bytes);
    if let Some(mut chk) = ExternalChecker::try_spawn() {
        chk.verify(&slab, &art.bytes).unwrap();
    }
    let last = b.unary(OP_EXTRACT, SORT_BV, 1, hot, (255 << 16) | 255);
    let delta = b.unary(OP_ZERO_EXT, SORT_BV, 8, last, 7);
    let changed = b.binary(OP_BXOR, SORT_BV, 8, rhs, delta);
    let bug = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, changed);
    let sat = solve(&b.finish(&[bug]), DEFAULT_CERT_MAX_BYTES);
    assert_eq!(sat.solve.status, SolveStatus::Sat);
    assert!(matches!(sat.cert, CertOutcome::NotApplicable));
}

#[test]
fn shared_factor_certificates_and_counterexamples() {
    use pare_bv_sat::bindag::*;
    use pare_bv_sat::bv_cert::solve_evbd_certified;
    use pare_bv_sat::sat::SolveStatus;
    use pare_bv_sat::smt2_parser::CutPlanOptions;

    let mut checker = ExternalChecker::try_spawn();
    let mut check = |slab: Vec<u8>, invalid: bool| {
        let r = solve_evbd_certified(
            &slab,
            10_000,
            true,
            true,
            false,
            1,
            CutPlanOptions::default(),
            DEFAULT_CERT_MAX_BYTES,
        )
        .unwrap();
        if invalid {
            assert_eq!(r.solve.status, SolveStatus::Sat);
            assert!(matches!(r.cert, CertOutcome::NotApplicable));
            assert!(r.solve.model.contains_key("x"));
            return;
        }
        assert_eq!(r.solve.status, SolveStatus::Unsat);
        let CertOutcome::Certified(art) = r.cert else {
            panic!("expected arithmetic proof")
        };
        if let Some(ref mut ck) = checker {
            ck.verify(&slab, &art.bytes).unwrap();
        }
    };

    // An even factor can erase a difference in the top input bit. Proving
    // operand equality is optional, and failure cannot decide this miter.
    for k in [2, 3] {
        let mut b = EvbdBuilder::new();
        let x = b.sym_bv("x", 32);
        let y = b.sym_bv("y", 32);
        let top = b.bv_u64(1 << 31, 32);
        let factor = b.bv_u64(k, 32);
        let sum = b.binary(OP_BADD, SORT_BV, 32, x, y);
        let shifted = b.binary(OP_BADD, SORT_BV, 32, sum, top);
        let a = b.binary(OP_BMUL, SORT_BV, 32, sum, factor);
        let c = b.binary(OP_BMUL, SORT_BV, 32, shifted, factor);
        let bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, a, c);
        check(b.finish(&[bad]), k == 3);
    }
}

#[test]
fn certified_divider_restores_both_outputs_before_model_extraction() {
    use pare_bv_sat::bindag::*;
    use pare_bv_sat::bv_cert::solve_evbd_certified;
    use pare_bv_sat::sat::SolveStatus;
    use pare_bv_sat::smt2_parser::CutPlanOptions;

    let mut checker = ExternalChecker::try_spawn();
    for (divisor, quotient, remainder) in [(7, 14, 2), (0, u64::MAX, 100)] {
        for reverse in [false, true] {
            for wrong in [None, Some(OP_BUDIV), Some(OP_BUREM)] {
                let mut b = EvbdBuilder::new();
                let x = b.sym_bv("x", 64);
                let d = b.sym_bv("d", 64);
                // Leave enough surrounding logic for the speculative solve.
                let product = b.binary(OP_BMUL, SORT_BV, 64, x, d);
                let mut words = vec![(x, 100), (d, divisor), (product, 100 * divisor)];
                let mut pair = [(OP_BUDIV, quotient), (OP_BUREM, remainder)];
                if reverse {
                    pair.reverse();
                }
                for (op, expected) in pair {
                    let word = b.binary(op, SORT_BV, 64, x, d);
                    words.push((word, expected ^ u64::from(wrong == Some(op))));
                }
                let mut roots = Vec::new();
                for (word, value) in words {
                    let constant = b.bv_u64(value, 64);
                    roots.push(b.binary(OP_EQ, SORT_BOOL, 1, word, constant));
                }
                let slab = b.finish(&roots);
                let result = solve_evbd_certified(
                    &slab, 10_000, true, false, false, 1, CutPlanOptions::default(),
                    DEFAULT_CERT_MAX_BYTES,
                ).unwrap();
                if wrong.is_none() {
                    assert_eq!(result.solve.status, SolveStatus::Sat);
                    assert!(matches!(result.cert, CertOutcome::NotApplicable));
                } else {
                    assert_eq!(result.solve.status, SolveStatus::Unsat);
                    let CertOutcome::Certified(art) = result.cert else { panic!("missing proof") };
                    if let Some(chk) = &mut checker {
                        chk.verify(&slab, &art.bytes).unwrap();
                    }
                }
            }
        }
    }
}

mod const_div {
    use super::{CertOutcome, DEFAULT_CERT_MAX_BYTES, ExternalChecker, ModelVal};
    use pare_bv_sat::bindag::*;
    use pare_bv_sat::bv_cert::{CertifiedEvbdResult, solve_evbd_certified};
    use pare_bv_sat::sat::SolveStatus;

    fn solve(slab: &[u8], ms: u64, budget: usize) -> CertifiedEvbdResult {
        solve_evbd_certified(slab, ms, true, false, false, 1, Default::default(), budget).unwrap()
    }

    fn miter(
        width: u16,
        d: u64,
        rem: bool,
        rhs: impl FnOnce(&mut EvbdBuilder, u32, u32) -> u32,
    ) -> Vec<u8> {
        let mut b = EvbdBuilder::new();
        let x = b.sym_bv("x", width);
        let k = b.bv_u64(d, width);
        let lhs = b.binary(if rem { OP_BUREM } else { OP_BUDIV }, SORT_BV, width, x, k);
        let other = rhs(&mut b, x, k);
        let root = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, other);
        b.finish(&[root])
    }

    fn reciprocal(w: u16, d: u64, m: u64, p: u32, rem: bool) -> Vec<u8> {
        miter(w, d, rem, |b, x, k| {
            // The 33-bit /7 multiplier needs a 65-bit product.
            let n = (2 * w).max(w + (64 - m.leading_zeros()) as u16);
            let a = b.unary(OP_ZERO_EXT, SORT_BV, n, x, (n - w).into());
            let mut number = |v: u64| {
                if n <= 64 {
                    b.bv_u64(v, n)
                } else {
                    let mut bytes = vec![0; usize::from(n).div_ceil(8)];
                    bytes[..8].copy_from_slice(&v.to_le_bytes());
                    b.bv_wide(&bytes, n)
                }
            };
            let magic = number(m);
            let shift = number(p.into());
            let product = b.binary(OP_BMUL, SORT_BV, n, a, magic);
            let hi = b.binary(OP_BLSHR, SORT_BV, n, product, shift);
            let q = b.unary(OP_EXTRACT, SORT_BV, w, hi, u32::from(w - 1) << 16);
            if rem {
                let qd = b.binary(OP_BMUL, SORT_BV, w, q, k);
                b.binary(OP_BSUB, SORT_BV, w, x, qd)
            } else {
                q
            }
        })
    }

    fn verified(slab: &[u8], checker: &mut Option<ExternalChecker>) {
        let res = solve(slab, 10000, DEFAULT_CERT_MAX_BYTES);
        assert_eq!(res.solve.status, SolveStatus::Unsat);
        let CertOutcome::Certified(art) = res.cert else {
            panic!("expected LRAT certificate")
        };
        assert!(art.bytes.len() <= DEFAULT_CERT_MAX_BYTES);
        assert_eq!(art.bytes[32..64], super::sha256_bytes(slab));
        if let Some(checker) = checker {
            checker.verify(slab, &art.bytes).unwrap();
            if art.num_steps > 1 {
                // Leave the header and the EVBD binding intact but truncate
                // the hint list for the final empty clause.
                assert!(
                    checker
                        .verify(slab, &art.bytes[..art.bytes.len() - 1])
                        .is_err()
                );
            }
        }
    }

    #[test]
    fn restoring_vs_reciprocal() {
        let mut checker = ExternalChecker::try_spawn();
        for (w, d, m, p) in [
            (8, 3, 0xab, 9),
            (8, 10, 0xcd, 11),
            (16, 3, 0xaaab, 17),
            (16, 7, 0x1_2493, 19),
            (16, 10, 0xcccd, 19),
            (16, 100, 0x1_47af, 23),
            (16, 255, 0x8081, 23),
            (32, 3, 0xaaaa_aaab, 33),
            (32, 5, 0xcccc_cccd, 34),
            (32, 7, 0x1_2492_4925, 35),
            (32, 10, 0xcccc_cccd, 35),
            (32, 255, 0x8080_8081, 39),
            (64, 3, 0xaaaa_aaaa_aaaa_aaab, 65),
            (64, 10, 0xcccc_cccc_cccc_cccd, 67),
        ] {
            for rem in [false, true] {
                verified(&reciprocal(w, d, m, p, rem), &mut checker);
            }
        }
    }

    #[test]
    fn zero_shifts_masks_and_single_comparison() {
        let mut checker = ExternalChecker::try_spawn();
        for w in [8, 16, 32, 64] {
            for rem in [false, true] {
                let zero = miter(w, 0, rem, |b, x, _| {
                    if rem {
                        x
                    } else {
                        b.bv_u64(u64::MAX >> (64 - w), w)
                    }
                });
                verified(&zero, &mut checker);
                let shift = if w == 64 { 4 } else { 3 };
                let d = 1 << shift;
                let slab = miter(w, d, rem, |b, x, _| {
                    let rhs = b.bv_u64(if rem { d - 1 } else { shift }, w);
                    b.binary(if rem { OP_BAND } else { OP_BLSHR }, SORT_BV, w, x, rhs)
                });
                verified(&slab, &mut checker);
            }
            let slab = miter(w, (1 << (w - 1)) + 1, false, |b, x, d| {
                let ge = b.binary(OP_UGEQ, SORT_BOOL, 1, x, d);
                let one = b.bv_u64(1, w);
                let zero = b.bv_u64(0, w);
                b.nary(OP_ITE, SORT_BV, w, 0, &[ge, one, zero])
            });
            verified(&slab, &mut checker);
        }
    }

    fn counterexample(slab: &[u8]) -> u32 {
        let result = solve(slab, 5000, DEFAULT_CERT_MAX_BYTES);
        assert_eq!(result.solve.status, SolveStatus::Sat);
        assert!(matches!(result.cert, CertOutcome::NotApplicable));
        let ModelVal::BvHex(x) = &result.solve.model["x"] else {
            panic!("expected x")
        };
        u32::from_str_radix(x.strip_prefix("0x").unwrap(), 16).unwrap()
    }

    #[test]
    fn mutants_have_arithmetic_counterexamples() {
        for (m, p) in [(0xcccc_cccc, 35), (0xcccc_cccd, 34), (0xcccc_cccd, 36)] {
            for rem in [false, true] {
                let x = counterexample(&reciprocal(32, 10, m, p, rem));
                let q = ((u64::from(x) * m) >> p) as u32;
                if rem {
                    assert_ne!(x % 10, x.wrapping_sub(q.wrapping_mul(10)))
                } else {
                    assert_ne!(x / 10, q)
                }
            }
        }
        let wrong = miter(32, 10, false, |b, x, _| {
            let eleven = b.bv_u64(11, 32);
            b.binary(OP_BUDIV, SORT_BV, 32, x, eleven)
        });
        let x = counterexample(&wrong);
        assert_ne!(x / 10, x / 11);
        for sign in [false, true] {
            let wrong = miter(32, 10, true, |b, x, k| {
                let q = b.binary(OP_BUDIV, SORT_BV, 32, x, k);
                let prod = b.binary(OP_BMUL, SORT_BV, 32, q, k);
                if sign {
                    b.binary(OP_BSUB, SORT_BV, 32, prod, x)
                } else {
                    let r = b.binary(OP_BSUB, SORT_BV, 32, x, prod);
                    let short = b.unary(OP_EXTRACT, SORT_BV, 3, r, 2 << 16);
                    b.unary(OP_ZERO_EXT, SORT_BV, 32, short, 29)
                }
            });
            let x = counterexample(&wrong);
            let r = x % 10;
            assert_ne!(r, if sign { r.wrapping_neg() } else { r & 7 });
        }
    }

    #[test]
    fn no_partial_certificates() {
        let slab = reciprocal(32, 10, 0xcccc_cccd, 35, false);
        let limited = solve(&slab, 1, DEFAULT_CERT_MAX_BYTES);
        assert!(matches!(limited.cert, CertOutcome::Timeout));
        assert_eq!(limited.solve.status, SolveStatus::Unknown);
        let tiny = reciprocal(8, 3, 0xab, 9, false);
        let capped = solve(&tiny, 5000, 64);
        assert!(matches!(capped.cert, CertOutcome::BudgetExceeded(_)));
    }
}
