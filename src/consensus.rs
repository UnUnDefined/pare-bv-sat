//! Smart non-linearity router and Bitwuzla dual-solver consensus / soundness-alarm harness.
//!
//! Architecture:
//! 1. **Static Non-Linearity Router (`classify_query`)**: inspects the AST in ~100ns.
//!    - Standard Pare queries (saturating/bitwise/affine/ring-normalizable) -> `PareFirst`.
//!    - Deeply non-linear queries (symbolic division/remainder, non-ring symbolic mul under
//!      comparisons/saturating/shifts, 64-bit symbolic mul, or large ASTs) -> `BitwuzlaFirst`.
//! 2. **Fast Search (`search_equiv`)**: runs concrete probes + ring_equiv first, then invokes
//!    ONLY the routed primary solver (and concretely self-verifies any SAT witness!).
//! 3. **Certified Admission (`certify_equiv`)**: runs BOTH `pare-bv-sat` and Bitwuzla (fed
//!    raw un-normalized `.smt2` from `smt2.rs`) concurrently in `std::thread::scope`.
//!    - `UNSAT` + `UNSAT` => `Admitted`
//!    - `UNSAT` + `SAT` (or vice versa) => `SoundnessAlarm` (identifies buggy solver via concrete eval!)
//!    - `UNSAT` (`pare-bv-sat`) + `UNKNOWN` (Bitwuzla timeout) => optional DRAT/RUP proof fallback.

use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::Mutex;
use std::time::Instant;

use crate::bv::{BvResult, concrete_counterexample, prove_equiv};
use crate::ir::{Expr, Guard, Op, eval_expr};
use crate::ring::ring_equiv;
use crate::smt2::{export_equiv_smt2, sha256_hex};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Route {
    /// Route to `pare-bv-sat` first (fastest for Pare Loop IR v2, saturating, bitwise, ring ops).
    PareFirst,
    /// Route to Bitwuzla first (best for symbolic div/rem, deep non-linear 32/64-bit mul, huge DAGs).
    BitwuzlaFirst,
}

#[derive(Debug, Clone)]
pub struct RouteDecision {
    pub route: Route,
    pub reason: &'static str,
    pub ast_nodes: usize,
    pub symbolic_muls: usize,
    pub has_symbolic_div_rem: bool,
    pub mul_under_nonlinear: bool,
}

/// Inspect an equivalence query in nanoseconds to decide whether `pare-bv-sat` or Bitwuzla
/// should run first during search.
pub fn classify_query(orig: &Expr, cand: &Expr, width: usize) -> RouteDecision {
    struct Stats {
        nodes: usize,
        sym_muls: usize,
        has_sym_div: bool,
        mul_under_nonlin: bool,
    }

    fn walk(e: &Expr, under_nonlin: bool, st: &mut Stats) {
        st.nodes += 1;
        match e {
            Expr::Var(_) | Expr::Lit(_) => {}
            Expr::Extract { expr, .. } | Expr::ZeroExt { expr, .. } | Expr::SignExt { expr, .. } => {
                walk(expr, under_nonlin, st);
            }
            Expr::Concat(a, b) => {
                walk(a, under_nonlin, st);
                walk(b, under_nonlin, st);
            }
            Expr::Bin(op, a, b) => {
                let is_const_a = matches!(a.as_ref(), Expr::Lit(_));
                let is_const_b = matches!(b.as_ref(), Expr::Lit(_));
                match op {
                    Op::UDiv | Op::URem => {
                        let pow2_const = matches!(b.as_ref(), Expr::Lit(c) if *c > 0 && c.is_power_of_two());
                        if !pow2_const {
                            st.has_sym_div = true;
                        }
                        walk(a, true, st);
                        walk(b, true, st);
                    }
                    Op::Mul => {
                        if !is_const_a && !is_const_b {
                            st.sym_muls += 1;
                            if under_nonlin {
                                st.mul_under_nonlin = true;
                            }
                        }
                        walk(a, under_nonlin, st);
                        walk(b, under_nonlin, st);
                    }
                    Op::Add | Op::Sub => {
                        walk(a, under_nonlin, st);
                        walk(b, under_nonlin, st);
                    }
                    Op::Shl if is_const_b => {
                        walk(a, under_nonlin, st);
                        walk(b, under_nonlin, st);
                    }
                    _ => {
                        walk(a, true, st);
                        walk(b, true, st);
                    }
                }
            }
        }
    }

    let mut st = Stats {
        nodes: 0,
        sym_muls: 0,
        has_sym_div: false,
        mul_under_nonlin: false,
    };
    walk(orig, false, &mut st);
    walk(cand, false, &mut st);

    let (route, reason) = if st.has_sym_div {
        (Route::BitwuzlaFirst, "non-power-of-two udiv/urem")
    } else if st.mul_under_nonlin && width >= 16 {
        (Route::BitwuzlaFirst, "symbolic mul nested inside non-ring op")
    } else if width >= 64 && (st.sym_muls >= 1 || st.nodes >= 25) {
        (Route::BitwuzlaFirst, "64-bit symbolic mul or large DAG")
    } else if st.sym_muls >= 2 && width >= 32 {
        (Route::BitwuzlaFirst, "multiple 32-bit symbolic muls")
    } else if st.nodes >= 48 {
        (Route::BitwuzlaFirst, "large AST (>=48 nodes)")
    } else {
        (Route::PareFirst, "standard Pare QF_BV workload")
    };

    RouteDecision {
        route,
        reason,
        ast_nodes: st.nodes,
        symbolic_muls: st.sym_muls,
        has_symbolic_div_rem: st.has_sym_div,
        mul_under_nonlinear: st.mul_under_nonlin,
    }
}

/// Persistent external Bitwuzla worker communicating over stdin/stdout (zero per-query startup cost).
pub struct BitwuzlaWorker {
    inner: Mutex<WorkerProcess>,
}

struct WorkerProcess {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

const PY_WORKER_SCRIPT: &str = r#"
import sys, json, bitwuzla as bz

for line in sys.stdin:
    line = line.strip()
    if not line:
        continue
    req = json.loads(line)
    smt2 = req["smt2"]
    timeout_ms = int(req.get("timeout_ms", 5000))
    tm = bz.TermManager()
    opts = bz.Options()
    opts.set(bz.Option.PRODUCE_MODELS, True)
    opts.set(bz.Option.TIME_LIMIT_PER, timeout_ms)
    parser = bz.Parser(tm, opts)
    try:
        parser.parse(smt2, parse_only=True, parse_file=False)
        solver = parser.bitwuzla()
        res = solver.check_sat()
        if res == bz.Result.UNSAT:
            resp = {"status": "unsat"}
        elif res == bz.Result.SAT:
            model = {}
            for fn in parser.get_declared_funs():
                name = fn.symbol()
                if name:
                    val = solver.get_value(fn)
                    model[name] = int(val.value(10))
            resp = {"status": "sat", "model": model}
        else:
            resp = {"status": "unknown"}
    except Exception as e:
        resp = {"status": "error", "error": str(e)}
    sys.stdout.write(json.dumps(resp) + "\n")
    sys.stdout.flush()
"#;

impl BitwuzlaWorker {
    /// Spawn a persistent Python Bitwuzla worker using the given Python interpreter path
    /// (e.g. from `PARE_BITWUZLA_PY` or `python3`).
    pub fn spawn_python(python_bin: &str) -> Result<Self, String> {
        let mut child = Command::new(python_bin)
            .args(["-u", "-c", PY_WORKER_SCRIPT])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("failed to spawn Bitwuzla worker ({python_bin}): {e}"))?;

        let stdin = child.stdin.take().ok_or("failed to open worker stdin")?;
        let stdout = BufReader::new(child.stdout.take().ok_or("failed to open worker stdout")?);
        Ok(Self {
            inner: Mutex::new(WorkerProcess { child, stdin, stdout }),
        })
    }

    /// Solve a raw `.smt2` string in the persistent Bitwuzla worker.
    pub fn check_smt2(&self, smt2: &str, timeout_ms: u64) -> Result<(BvResult, u128), String> {
        let t0 = Instant::now();
        let mut guard = self.inner.lock().map_err(|_| "BitwuzlaWorker mutex poisoned")?;

        // Escape smt2 string minimally as JSON string (no external serde dependency).
        let mut escaped = String::with_capacity(smt2.len() + 32);
        for ch in smt2.chars() {
            match ch {
                '\\' => escaped.push_str("\\\\"),
                '"' => escaped.push_str("\\\""),
                '\n' => escaped.push_str("\\n"),
                '\r' => escaped.push_str("\\r"),
                '\t' => escaped.push_str("\\t"),
                c => escaped.push(c),
            }
        }
        let req = format!("{{\"smt2\":\"{escaped}\",\"timeout_ms\":{timeout_ms}}}\n");
        guard
            .stdin
            .write_all(req.as_bytes())
            .and_then(|_| guard.stdin.flush())
            .map_err(|e| format!("failed writing to Bitwuzla worker: {e}"))?;

        let mut resp = String::new();
        let n = guard
            .stdout
            .read_line(&mut resp)
            .map_err(|e| format!("failed reading from Bitwuzla worker: {e}"))?;
        if n == 0 {
            return Err("Bitwuzla worker closed stdout unexpectedly".to_string());
        }
        let elapsed_us = t0.elapsed().as_micros();
        let parsed = parse_worker_response(&resp)?;
        Ok((parsed, elapsed_us))
    }
}

impl Drop for BitwuzlaWorker {
    fn drop(&mut self) {
        if let Ok(mut g) = self.inner.lock() {
            let _ = g.child.kill();
            let _ = g.child.wait();
        }
    }
}

/// Minimal zero-dependency JSON parser for `{"status": "...", "model": {"k": 123, ...}}`.
fn parse_worker_response(line: &str) -> Result<BvResult, String> {
    if line.contains("\"status\": \"unsat\"") || line.contains("\"status\":\"unsat\"") {
        return Ok(BvResult::Unsat);
    }
    if line.contains("\"status\": \"unknown\"") || line.contains("\"status\":\"unknown\"") {
        return Ok(BvResult::Unknown);
    }
    if line.contains("\"status\": \"error\"") || line.contains("\"status\":\"error\"") {
        return Err(format!("Bitwuzla worker error: {}", line.trim()));
    }
    if line.contains("\"status\": \"sat\"") || line.contains("\"status\":\"sat\"") {
        let mut model = BTreeMap::new();
        if let Some(mpos) = line.find("\"model\"") {
            if let Some(brace_open) = line[mpos..].find('{') {
                let rest = &line[mpos + brace_open + 1..];
                if let Some(brace_close) = rest.find('}') {
                    let body = &rest[..brace_close];
                    for pair in body.split(',') {
                        let pair = pair.trim();
                        if pair.is_empty() {
                            continue;
                        }
                        if let Some((k_raw, v_raw)) = pair.split_once(':') {
                            let key = k_raw.trim().trim_matches('"').to_string();
                            if let Ok(val) = v_raw.trim().parse::<u64>() {
                                model.insert(key, val);
                            }
                        }
                    }
                }
            }
        }
        return Ok(BvResult::Sat(model));
    }
    Err(format!("unexpected Bitwuzla worker response: {}", line.trim()))
}

#[derive(Debug, Clone)]
pub enum ConsensusVerdict {
    /// Both `pare-bv-sat` and Bitwuzla independently returned `UNSAT` on the raw obligation.
    AdmittedDualUnsat {
        route: RouteDecision,
        smt2_sha256: String,
        pare_us: u128,
        bitwuzla_us: u128,
    },
    /// `pare-bv-sat` proved `UNSAT` AND passed independent DRAT/RUP checking while Bitwuzla timed out.
    AdmittedDratFallback {
        route: RouteDecision,
        smt2_sha256: String,
        pare_us: u128,
        bitwuzla_us: u128,
    },
    /// Concretely verified counterexample (`orig(model) != cand(model)`).
    RejectedSat {
        route: RouteDecision,
        solver: &'static str,
        model: BTreeMap<String, u64>,
        elapsed_us: u128,
    },
    /// Fail-closed rejection: neither dual consensus nor DRAT fallback succeeded.
    RejectedInconclusive {
        route: RouteDecision,
        pare_res: BvResult,
        bitwuzla_res: BvResult,
    },
    /// HARD SOUNDNESS ALARM: one solver claimed `UNSAT` while the other produced a concrete `SAT` witness!
    SoundnessAlarm {
        culprit: &'static str,
        pare_res: BvResult,
        bitwuzla_res: BvResult,
        smt2: String,
    },
}

/// Fast routed search: concrete filter -> ring_equiv -> single routed primary solver.
/// Ideal for exploring hundreds/thousands of candidates before admission.
pub fn search_equiv_routed(
    orig: &Expr,
    cand: &Expr,
    guard: &Guard,
    width: usize,
    bitwuzla: Option<&BitwuzlaWorker>,
    timeout_ms: u64,
) -> Result<(BvResult, RouteDecision, &'static str, u128), String> {
    let t0 = Instant::now();
    let decision = classify_query(orig, cand, width);

    // Always try nanosecond syntactic, ring, and concrete checks first!
    if orig == cand {
        return Ok((BvResult::Unsat, decision, "syntactic", t0.elapsed().as_micros()));
    }
    if matches!(guard, Guard::Always) {
        let out_w = orig.infer_width(width as u32);
        if out_w == cand.infer_width(width as u32) && ring_equiv(orig, cand, out_w) {
            return Ok((BvResult::Unsat, decision, "ring_equiv", t0.elapsed().as_micros()));
        }
    }
    if let Some(cex) = concrete_counterexample(orig, cand, guard, width) {
        return Ok((BvResult::Sat(cex), decision, "concrete_probe", t0.elapsed().as_micros()));
    }

    match (decision.route, bitwuzla) {
        (Route::BitwuzlaFirst, Some(bz)) => {
            let smt2 = export_equiv_smt2(orig, cand, guard, width as u32);
            let (res, _) = bz.check_smt2(&smt2, timeout_ms)?;
            if let BvResult::Sat(ref m) = res {
                let ov = eval_expr(orig, m, width as u32);
                let cv = eval_expr(cand, m, width as u32);
                if ov == cv {
                    return Err(format!("Bitwuzla returned spurious SAT model: {m:?}"));
                }
            }
            Ok((res, decision, "bitwuzla", t0.elapsed().as_micros()))
        }
        _ => {
            let res = prove_equiv(orig, cand, guard, width, false)?;
            Ok((res, decision, "pare-bv-sat", t0.elapsed().as_micros()))
        }
    }
}

/// Fail-closed dual-solver certification gate for winning theorems.
/// Runs `pare-bv-sat` and Bitwuzla (on raw un-normalized `.smt2`) in parallel!
pub fn certify_equiv_consensus(
    orig: &Expr,
    cand: &Expr,
    guard: &Guard,
    width: usize,
    bitwuzla: &BitwuzlaWorker,
    timeout_ms: u64,
    allow_drat_fallback: bool,
) -> Result<ConsensusVerdict, String> {
    let route = classify_query(orig, cand, width);
    let smt2 = export_equiv_smt2(orig, cand, guard, width as u32);
    let smt2_sha = sha256_hex(smt2.as_bytes());

    // Run both independent solvers concurrently on the raw theorem!
    let (pare_out, bz_out) = std::thread::scope(|s| {
        let pare_handle = s.spawn(|| {
            let t0 = Instant::now();
            let res = prove_equiv(orig, cand, guard, width, false);
            (res, t0.elapsed().as_micros())
        });
        let bz_handle = s.spawn(|| bitwuzla.check_smt2(&smt2, timeout_ms));
        (
            pare_handle.join().expect("pare-bv-sat thread panicked"),
            bz_handle.join().expect("bitwuzla thread panicked"),
        )
    });

    let (pare_res, pare_us) = (pare_out.0?, pare_out.1);
    let (bz_res, bz_us) = bz_out?;

    match (&pare_res, &bz_res) {
        (BvResult::Unsat, BvResult::Unsat) => Ok(ConsensusVerdict::AdmittedDualUnsat {
            route,
            smt2_sha256: smt2_sha,
            pare_us,
            bitwuzla_us: bz_us,
        }),
        (BvResult::Sat(m), BvResult::Sat(_)) => Ok(ConsensusVerdict::RejectedSat {
            route,
            solver: "both",
            model: m.clone(),
            elapsed_us: pare_us.min(bz_us),
        }),
        // Check for SOUNDNESS DISAGREEMENT!
        (BvResult::Unsat, BvResult::Sat(m)) => {
            let ov = eval_expr(orig, m, width as u32);
            let cv = eval_expr(cand, m, width as u32);
            let culprit = if ov != cv { "pare-bv-sat" } else { "bitwuzla" };
            Ok(ConsensusVerdict::SoundnessAlarm {
                culprit,
                pare_res,
                bitwuzla_res: bz_res,
                smt2,
            })
        }
        (BvResult::Sat(m), BvResult::Unsat) => {
            let ov = eval_expr(orig, m, width as u32);
            let cv = eval_expr(cand, m, width as u32);
            let culprit = if ov != cv { "bitwuzla" } else { "pare-bv-sat" };
            Ok(ConsensusVerdict::SoundnessAlarm {
                culprit,
                pare_res,
                bitwuzla_res: bz_res,
                smt2,
            })
        }
        // One solver found a valid concrete counterexample while the other timed out.
        (BvResult::Sat(m), BvResult::Unknown) => Ok(ConsensusVerdict::RejectedSat {
            route,
            solver: "pare-bv-sat",
            model: m.clone(),
            elapsed_us: pare_us,
        }),
        (BvResult::Unknown, BvResult::Sat(m)) => {
            let ov = eval_expr(orig, m, width as u32);
            let cv = eval_expr(cand, m, width as u32);
            if ov == cv {
                return Err(format!("Bitwuzla returned spurious SAT model: {m:?}"));
            }
            Ok(ConsensusVerdict::RejectedSat {
                route,
                solver: "bitwuzla",
                model: m.clone(),
                elapsed_us: bz_us,
            })
        }
        // `pare-bv-sat` proved UNSAT while Bitwuzla timed out: optionally verify via independent DRAT!
        (BvResult::Unsat, BvResult::Unknown) if allow_drat_fallback => {
            let t_drat = Instant::now();
            let drat_res = prove_equiv(orig, cand, guard, width, true)?;
            if drat_res == BvResult::Unsat {
                Ok(ConsensusVerdict::AdmittedDratFallback {
                    route,
                    smt2_sha256: smt2_sha,
                    pare_us: pare_us + t_drat.elapsed().as_micros(),
                    bitwuzla_us: bz_us,
                })
            } else {
                Ok(ConsensusVerdict::RejectedInconclusive {
                    route,
                    pare_res,
                    bitwuzla_res: bz_res,
                })
            }
        }
        _ => Ok(ConsensusVerdict::RejectedInconclusive {
            route,
            pare_res,
            bitwuzla_res: bz_res,
        }),
    }
}
