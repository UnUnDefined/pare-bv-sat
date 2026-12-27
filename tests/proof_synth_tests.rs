//! The truth tables below are independent finite oracles for discovery.
//! A separate transport harness runs the real checker on *every* emitted
//! certificate and on satisfiable mutations of the returned obligations.
use pare_bv_sat::json_cli::{Json, handle_request_json, parse_json};
use std::collections::{BTreeMap, BTreeSet};

fn raw(q: &str) -> BTreeMap<String, Json> {
    parse_json(&handle_request_json(q, None))
        .unwrap()
        .as_obj()
        .unwrap()
        .clone()
}
fn run(q: &str) -> BTreeMap<String, Json> {
    let r = raw(q);
    assert_eq!(r["ok"], Json::Bool(true), "{q} -> {r:?}");
    r
}

#[test]
fn ping_and_boundaries() {
    for cmd in ["cmd", "op"] {
        let ping = run(&format!(r#"{{"{cmd}":"ping"}}"#));
        for k in [
            "proof_synth_v1",
            "mus_mcs_v1",
            "backbone_equiv_v1",
            "craig_interpolate_v1",
            "cegis_cost_and_split_v1",
        ] {
            assert_eq!(ping[k], Json::Bool(true));
        }
    }
    for q in [
        r#"{"op":"extract_mus_mcs","smt2_base":"","assumptions":[{"id":"b","smt2":"true"},{"id":"b","smt2":"false"}]}"#,
        r#"{"op":"extract_mus_mcs","smt2_base":"","assumptions":[{"id":"a","smt2":"true false"}]}"#,
        r#"{"op":"extract_backbone_equiv","smt2_base":"","terms":[{"id":"x","smt2":"true","width":2}]}"#,
        r#"{"op":"craig_interpolate","decls_smt2":"(assert false)","a_smt2":"true","b_smt2":"true","shared_vars":[]}"#,
        r#"{"op":"craig_interpolate","decls_smt2":"(declare-const x Bool)","a_smt2":"x","b_smt2":"(not x)","shared_vars":[]}"#,
        r#"{"op":"cegis_synth","params":[["op",1]],"spec_smt2":"true","optimize_cost":true,"candidate_costs":[18446744073709551615,1]}"#,
        r#"{"op":"cegis_synth","params":[["p",0]],"inputs":[["x",0]],"spec_smt2":"x","sketch_smt2":"p","allow_branchless_split":true,"split_predicates":["p"]}"#,
    ] {
        assert_eq!(raw(q)["ok"], Json::Bool(false), "{q}");
    }
    let r = run(
        r#"{"op":"extract_mus_mcs","smt2_base":"(assert false)","assumptions":[],"emit_cert":true,"max_cert_bytes":1}"#,
    );
    assert_eq!(r["cert_status"].as_str().unwrap(), "budget_exceeded");
    assert!(r["mus_ids"].as_array().unwrap().is_empty());
    assert!(r["mcs_sets"].as_array().unwrap().is_empty());
}

fn mask(ids: &Json) -> usize {
    ids.as_array().unwrap().iter().fold(0, |m, id| {
        m | 1 << id.as_str().unwrap().parse::<usize>().unwrap()
    })
}

// Bit i is the value for x = i & 1, y = i >> 1.
const BOOL: [&str; 16] = [
    "false",
    "(not (or x y))",
    "(and x (not y))",
    "(not y)",
    "(and y (not x))",
    "(not x)",
    "(xor x y)",
    "(not (and x y))",
    "(and x y)",
    "(= x y)",
    "x",
    "(=> y x)",
    "y",
    "(=> x y)",
    "(or x y)",
    "true",
];
const DECL: &str = "(declare-const x Bool)(declare-const y Bool)";

#[test]
fn mus_and_all_corrections_exhaustive() {
    // All ordered triples of predicates on two bits, including duplicates,
    // inconsistent singletons, empty cores and independent conflicts.
    for n in 0..4096 {
        let tables = [n & 15, (n >> 4) & 15, n >> 8];
        let items = tables
            .iter()
            .enumerate()
            .map(|(i, &t)| format!(r#"{{"id":"{i}","smt2":"{}"}}"#, BOOL[t]))
            .collect::<Vec<_>>()
            .join(",");
        let r = run(&format!(
            r#"{{"op":"extract_mus_mcs","smt2_base":"{DECL}","assumptions":[{items}],"max_mcs":8}}"#
        ));
        let sat = |set: usize| {
            (0..3)
                .filter(|i| set & (1 << i) != 0)
                .fold(15, |v, i| v & tables[i])
                != 0
        };
        if !sat(7) {
            let mus = mask(&r["mus_ids"]);
            assert!(!sat(mus), "{items}");
            for i in 0..3 {
                if mus & (1 << i) != 0 {
                    assert!(sat(mus ^ (1 << i)), "{items}");
                }
            }
        } else {
            assert!(!r.contains_key("mus_ids"));
        }
        let expected: BTreeSet<_> = (0..8)
            .filter(|&drop| {
                sat(7 ^ drop) && (0..3).all(|i| drop & (1 << i) == 0 || !sat((7 ^ drop) | (1 << i)))
            })
            .collect();
        let sets = r["mcs_sets"].as_array().unwrap();
        assert_eq!(sets.len(), expected.len(), "{items} {sets:?}");
        assert_eq!(
            sets.iter().map(mask).collect::<BTreeSet<_>>(),
            expected,
            "{items}"
        );
    }
}

#[test]
fn goal_and_bounded_exclusions() {
    let r = run(
        r#"{"op":"extract_mus_mcs","smt2_base":"(declare-const x Bool)","assumptions":[{"id":"x","smt2":"x ; comment"}],"goal_smt2":"(not x)","max_mcs":0}"#,
    );
    assert_eq!(r["mus_ids"], parse_json(r#"["x"]"#).unwrap());
    assert!(r["mcs_sets"].as_array().unwrap().is_empty());
    let r = run(
        r#"{"op":"extract_mus_mcs","smt2_base":"(declare-const x Bool)","relax_guards":[{"id":"x","smt2":"x"},{"id":"nx","smt2":"(not x)"},{"id":"yes","smt2":"true"}],"mode":"mcs","max_mcs":1}"#,
    );
    assert_eq!(r["mcs_sets"].as_array().unwrap().len(), 1);
    assert!(!r.contains_key("mus_ids"));
}

#[test]
fn exact_backbone_by_independent_truth_tables() {
    let terms = BOOL
        .iter()
        .enumerate()
        .map(|(i, t)| format!(r#"{{"id":"{i}","smt2":"{t}"}}"#))
        .collect::<Vec<_>>()
        .join(",");
    for (base, cond) in BOOL.iter().enumerate() {
        let r = run(&format!(
            r#"{{"op":"extract_backbone_equiv","smt2_base":"{DECL}(assert {cond})","terms":[{terms}]}}"#
        ));
        if base == 0 {
            assert_eq!(r["status"].as_str().unwrap(), "unsat");
            continue;
        }
        let masks = r["backbone"].as_array().unwrap();
        assert_eq!(masks.len(), 16);
        let mut expected = BTreeSet::new();
        for (i, item) in masks.iter().enumerate() {
            let m = item.as_obj().unwrap();
            assert_eq!(
                m["known_one_mask"].as_str().unwrap(),
                if base & i == base { "0x1" } else { "0x0" }
            );
            assert_eq!(
                m["known_zero_mask"].as_str().unwrap(),
                if base & i == 0 { "0x1" } else { "0x0" }
            );
            for j in 0..i {
                if (i ^ j) & base == 0 {
                    expected.insert((1 << i) | (1 << j));
                }
            }
        }
        let pairs = r["equiv_pairs"].as_array().unwrap();
        assert_eq!(pairs.len(), expected.len());
        assert_eq!(pairs.iter().map(mask).collect::<BTreeSet<_>>(), expected);
    }
}

#[test]
fn wide_masks_and_probe_switches() {
    let q = r#"{"op":"extract_backbone_equiv","smt2_base":"(declare-const x (_ BitVec 129))(assert (= ((_ extract 128 128) x) #b1))","terms":[{"id":"x","width":129,"smt2":"x"},{"id":"y","smt2":"(bvor x (bvshl (_ bv1 129) (_ bv128 129)))"}],"probe_equiv":false}"#;
    let r = run(q);
    assert_eq!(
        r["backbone"].as_array().unwrap()[0].as_obj().unwrap()["known_one_mask"]
            .as_str()
            .unwrap(),
        "0x100000000000000000000000000000000"
    );
    assert!(r["equiv_pairs"].as_array().unwrap().is_empty());
    let r = run(&q.replace("probe_equiv", "probe_bits"));
    assert!(r["backbone"].as_array().unwrap().is_empty());
    assert_eq!(r["equiv_pairs"].as_array().unwrap().len(), 1);
}

#[test]
fn craig_all_boolean_partitions() {
    for (a, left) in BOOL.iter().enumerate() {
        for (b, right) in BOOL.iter().enumerate() {
            let r = run(&format!(
                r#"{{"op":"craig_interpolate","decls_smt2":"{DECL}","a_smt2":"{left}","b_smt2":"{right}","shared_vars":["x","y"]}}"#
            ));
            if a & b == 0 {
                assert_eq!(r["status"].as_str().unwrap(), "unsat", "{r:?}");
                assert!(r.contains_key("interpolant_smt2"));
            } else {
                let m = r["counterexample"].as_obj().unwrap();
                let i = usize::from(m["x"].as_bool().unwrap())
                    + 2 * usize::from(m["y"].as_bool().unwrap());
                assert_ne!(a & b & (1 << i), 0);
            }
        }
    }
}

#[test]
fn craig_locals_and_quoted_interface() {
    let r = run(
        r#"{"op":"craig_interpolate","decls_smt2":"(declare-const |shared value| (_ BitVec 8))(declare-const localA (_ BitVec 8))(declare-const localB (_ BitVec 8))","a_smt2":"(and (= localA #x04) (bvule |shared value| localA))","b_smt2":"(and (= localB #x09) (bvuge |shared value| localB))","shared_vars":["shared value"]}"#,
    );
    let i = r["interpolant_smt2"].as_str().unwrap();
    assert!(i.contains("|shared value|") && !i.contains("local"), "{i}");
}

#[test]
fn weighted_predicate_and_default_split() {
    let r = run(
        r#"{"op":"cegis_synth","params":[["p",0],["q",0]],"spec_smt2":"(or p q)","optimize_cost":true,"candidate_costs":[{"smt2":"p","cost":12},{"smt2":"q","cost":4}]}"#,
    );
    assert_eq!(r["cost"], Json::Int(4));
    assert_eq!(r["optimal"], Json::Bool(true));
    let r = run(
        r#"{"op":"cegis_synth","params":[["k",8]],"inputs":[["x",8]],"sketch_smt2":"(define-fun t () (_ BitVec 8) (bvadd x k)) t","spec_smt2":"(bvadd x (ite (bvslt x #x00) #x11 #x02))","allow_branchless_split":true}"#,
    );
    let split = r["split"].as_obj().unwrap();
    assert_eq!(
        split["params_true"].as_obj().unwrap()["k"]
            .as_str()
            .unwrap(),
        "0x11"
    );
    assert_eq!(
        split["params_false"].as_obj().unwrap()["k"]
            .as_str()
            .unwrap(),
        "0x02"
    );
    assert!(!r.contains_key("params"));
}

#[cfg(target_os = "linux")]
fn wire(mode: &str) {
    let checker = std::env::var("EVIS_CERT_CHECK").unwrap_or_else(|_| {
        "/home/micah/work/eviscerate/tools/evis_cert_check/target/release/evis-cert-check"
            .to_owned()
    });
    if !std::path::Path::new(&checker).exists() && std::env::var_os("EVIS_CERT_CHECK").is_none() {
        eprintln!("external checker unavailable, set EVIS_CERT_CHECK for the live {mode} test");
        return;
    }
    let status = std::process::Command::new("python3")
        .args([
            "-B",
            "tests/proof_synth_wire.py",
            env!("CARGO_BIN_EXE_pare-bv-sat"),
            &checker,
            mode,
        ])
        .status()
        .unwrap();
    assert!(status.success());
}

#[cfg(target_os = "linux")]
#[test]
fn serve_ndjson_and_semantic_mutants() {
    wire("base64")
}
#[cfg(target_os = "linux")]
#[test]
fn serve_binary() {
    wire("binary")
}
#[cfg(target_os = "linux")]
#[test]
fn serve_memfd() {
    wire("memfd")
}
