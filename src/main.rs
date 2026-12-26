//! Benchmark, regression, and dual-solver (pare-bv-sat + Bitwuzla) consensus runner.
//!
//! Usage:
//!   pare-bv-sat [--iters N] [--drat] [--bitwuzla /path/to/python-with-bitwuzla]

use std::time::Instant;

use pare_bv_sat::bv::{BvResult, prove_equiv};
use pare_bv_sat::consensus::{
    BitwuzlaWorker, ConsensusVerdict, certify_equiv_consensus, search_equiv_routed,
};
use pare_bv_sat::fold_search::{Absorber, discover_fold, steady_input};
use pare_bv_sat::ir::{Expr, Guard, Op, eval_u32_dsk};
use pare_bv_sat::superopt::{MASK32, superoptimize};

fn b(op: Op, a: Expr, c: Expr) -> Expr {
    Expr::bin(op, a, c)
}
fn v(name: &str) -> Expr {
    Expr::var(name)
}
fn lit(val: u64) -> Expr {
    Expr::lit(val)
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    if args.iter().any(|a| a == "-V" || a == "--version") {
        println!("pare-bv-sat {}+evbd", env!("CARGO_PKG_VERSION"));
        return Ok(());
    }
    if args.iter().any(|a| a == "-h" || a == "--help") {
        println!(
            "pare-bv-sat — Zero-dependency incremental QF_BV + CDCL solver for Pare\n\n\
             Usage:\n  \
               pare-bv-sat --json [--threads N] [--bitwuzla <python>]                    One-shot JSON request on stdin\n  \
               pare-bv-sat --serve [--threads N] [--bitwuzla <python>]                   Persistent NDJSON server on stdin/stdout\n  \
               pare-bv-sat --serve-bin [--sock-fd <fd>] [--threads N] [--bitwuzla <py>]  Persistent EVBD v1 binary-DAG & memfd server\n  \
               pare-bv-sat [--iters N] [--drat] [--bitwuzla <py>]                        Run Pare benchmark & consensus suite\n  \
               pare-bv-sat --version                                                     Print version\n\n\
             Options:\n  \
               --threads N        Max threads for COI SIMD lane decomposition (0 = auto up to 8, 1 = sequential)\n  \
               --sock-fd <fd>     Inherited AF_UNIX socket fd for zero-copy SCM_RIGHTS memfd requests (--serve-bin)\n\n\
             Environment:\n  \
               PARE_BITWUZLA_PY   Path to Python binary with `bitwuzla` installed (enables dual consensus & BitwuzlaFirst routing)"
        );
        return Ok(());
    }

    let json_mode = args.iter().any(|a| a == "--json");
    let serve_mode = args.iter().any(|a| a == "--serve");
    let serve_bin_mode = args.iter().any(|a| a == "--serve-bin");
    let sock_fd: Option<i32> = match args.iter().position(|a| a == "--sock-fd") {
        Some(i) => {
            let val = args
                .get(i + 1)
                .ok_or_else(|| "--sock-fd requires an integer file descriptor".to_string())?
                .parse::<i32>()
                .map_err(|_| "invalid integer passed to --sock-fd".to_string())?;
            Some(val)
        }
        None => None,
    };
    let verify_drat = args.iter().any(|a| a == "--drat");
    let threads: usize = args
        .iter()
        .position(|a| a == "--threads")
        .and_then(|i| args.get(i + 1))
        .and_then(|s| s.parse().ok())
        .unwrap_or(0);
    pare_bv_sat::json_cli::set_default_threads(threads);
    let iters: usize = args
        .iter()
        .position(|a| a == "--iters")
        .and_then(|i| args.get(i + 1))
        .and_then(|s| s.parse().ok())
        .unwrap_or(1);
    let bitwuzla_py: Option<String> = args
        .iter()
        .position(|a| a == "--bitwuzla")
        .and_then(|i| args.get(i + 1))
        .cloned()
        .or_else(|| std::env::var("PARE_BITWUZLA_PY").ok());

    if json_mode || serve_mode || serve_bin_mode {
        let bz = match bitwuzla_py.as_deref() {
            Some(py) => Some(BitwuzlaWorker::spawn_python(py)?),
            None => None,
        };
        if serve_bin_mode {
            return pare_bv_sat::bindag::run_serve_bin(sock_fd, bz.as_ref());
        } else if serve_mode {
            return pare_bv_sat::json_cli::run_serve(bz.as_ref());
        } else {
            return pare_bv_sat::json_cli::run_oneshot(bz.as_ref());
        }
    }

    println!(
        "=== pare-bv-sat benchmark (DRAT: {}, Bitwuzla consensus: {}, iters: {}) ===",
        if verify_drat { "ON" } else { "OFF" },
        if bitwuzla_py.is_some() { "ON" } else { "OFF" },
        iters
    );

    let superopt_cases: Vec<(&str, Expr, Vec<&str>)> = vec![
        (
            "stock_reconciliation",
            b(Op::Add, b(Op::Min, v("src"), v("dst")), b(Op::SatSub, v("src"), v("dst"))),
            vec!["dst", "src"],
        ),
        (
            "raise_floor",
            b(
                Op::Min,
                b(Op::SatAdd, v("dst"), b(Op::SatSub, v("src"), v("dst"))),
                v("k"),
            ),
            vec!["dst", "src", "k"],
        ),
        (
            "threshold_interval_abduction",
            b(
                Op::Max,
                v("dst"),
                b(Op::Shr, b(Op::SatSub, v("src"), v("k")), lit(3)),
            ),
            vec!["dst", "src", "k"],
        ),
        (
            "distance",
            b(
                Op::Min,
                b(
                    Op::Sub,
                    b(Op::Max, v("dst"), v("src")),
                    b(Op::Min, v("dst"), v("src")),
                ),
                v("k"),
            ),
            vec!["dst", "src", "k"],
        ),
        (
            "blend",
            b(
                Op::Or,
                b(Op::And, v("dst"), b(Op::Xor, v("k"), lit(MASK32))),
                b(Op::And, v("src"), v("k")),
            ),
            vec!["dst", "src", "k"],
        ),
        (
            "scaled_add",
            b(Op::Add, v("dst"), b(Op::Mul, v("src"), v("k"))),
            vec!["dst", "src", "k"],
        ),
        (
            "distributive_factor",
            b(
                Op::Add,
                b(Op::Mul, v("dst"), v("k")),
                b(Op::Mul, v("src"), v("k")),
            ),
            vec!["dst", "src", "k"],
        ),
    ];

    println!("\n--- Superoptimizer Cases (from tools/test_pare_superopt.py) ---");
    let mut total_superopt_us = 0u128;
    let mut winning_theorems: Vec<(String, Expr, Expr, Guard)> = Vec::new();
    for (name, expr, roles) in &superopt_cases {
        let mut best_us = u128::MAX;
        let mut last_res = None;
        for _ in 0..iters {
            let t0 = Instant::now();
            let res = superoptimize(expr, roles, 4, verify_drat)?;
            best_us = best_us.min(t0.elapsed().as_micros());
            last_res = Some(res);
        }
        let res = last_res.unwrap();
        total_superopt_us += best_us;
        if res.improved {
            winning_theorems.push((
                format!("{name}:best"),
                expr.clone(),
                res.best.clone(),
                Guard::Always,
            ));
        }
        for g in &res.guards {
            winning_theorems.push((
                format!("{name}:{}", g.name),
                expr.clone(),
                g.expr.clone(),
                g.guard.clone(),
            ));
        }
        let guards_summary: Vec<String> = res
            .guards
            .iter()
            .map(|g| format!("{}=>{} ({})", g.name, g.expr, g.effect))
            .collect();
        println!(
            "  {:<30} {:>7.3} ms | best={} | guards=[{}]",
            name,
            best_us as f64 / 1000.0,
            res.best,
            guards_summary.join(", ")
        );
    }
    println!(
        "  TOTAL superopt suite:          {:>7.3} ms",
        total_superopt_us as f64 / 1000.0
    );

    println!("\n--- Adversarial Counterexample Checks ---");
    {
        let t0 = Instant::now();
        let orig = b(Op::SatAdd, v("dst"), v("src"));
        let bad = b(Op::Add, v("dst"), v("src"));
        let BvResult::Sat(m) = prove_equiv(&orig, &bad, &Guard::Always, 32, false)? else {
            return Err("expected SAT counterexample for sat_add vs add".into());
        };
        let d = m.get("dst").copied().unwrap_or(0) as u32;
        let s = m.get("src").copied().unwrap_or(0) as u32;
        assert_ne!(eval_u32_dsk(&orig, d, s, 0), eval_u32_dsk(&bad, d, s, 0));
        println!(
            "  sat_add != add                 {:>7.3} ms | cex: dst={d:#x}, src={s:#x}",
            t0.elapsed().as_micros() as f64 / 1000.0
        );
    }
    {
        let t0 = Instant::now();
        let expr = b(
            Op::Max,
            v("dst"),
            b(Op::Shr, b(Op::SatSub, v("src"), v("k")), lit(3)),
        );
        let BvResult::Sat(m) = prove_equiv(&expr, &v("dst"), &Guard::Ge(0xFFFF_FFF7), 32, false)?
        else {
            return Err("expected SAT counterexample for off-by-one guard".into());
        };
        let d = m.get("dst").copied().unwrap_or(0) as u32;
        let s = m.get("src").copied().unwrap_or(0) as u32;
        let k = m.get("k").copied().unwrap_or(0) as u32;
        assert!(k >= 0xFFFF_FFF7 && eval_u32_dsk(&expr, d, s, k) != d);
        println!(
            "  guard off-by-one (0xFFFFFFF7)  {:>7.3} ms | cex: dst={d:#x}, src={s:#x}, k={k:#x}",
            t0.elapsed().as_micros() as f64 / 1000.0
        );
    }

    println!("\n--- Fold Discovery Cases (from tools/test_fold_search.py) ---");
    let fold_cases: Vec<(&str, Expr, Option<Absorber>, Option<Op>)> = vec![
        (
            "balance_sat_sub_max",
            b(Op::Max, b(Op::SatSub, v("acc"), v("elem")), v("k")),
            Some(Absorber::ParamK),
            Some(Op::SatAdd),
        ),
        (
            "wrapping_sub_max",
            b(Op::Max, b(Op::Sub, v("acc"), v("elem")), v("k")),
            None,
            None,
        ),
        (
            "clamped_sat_add_27",
            b(Op::Min, b(Op::SatAdd, v("acc"), v("elem")), lit(27)),
            Some(Absorber::Lit(27)),
            Some(Op::SatAdd),
        ),
        ("wrapping_sub", b(Op::Sub, v("acc"), v("elem")), None, Some(Op::Add)),
        ("bitwise_or", b(Op::Or, v("acc"), v("elem")), Some(Absorber::Lit(MASK32)), Some(Op::Or)),
        ("bitwise_and", b(Op::And, v("acc"), v("elem")), Some(Absorber::Lit(0)), Some(Op::And)),
        (
            "sat_sub_2x",
            b(Op::SatSub, v("acc"), b(Op::Mul, lit(2), v("elem"))),
            Some(Absorber::Lit(0)),
            None,
        ),
    ];

    let mut total_fold_us = 0u128;
    for (name, step, exp_abs, exp_merge) in &fold_cases {
        let mut best_us = u128::MAX;
        let mut last = None;
        for _ in 0..iters {
            let t0 = Instant::now();
            let res = discover_fold(step, verify_drat)?;
            best_us = best_us.min(t0.elapsed().as_micros());
            last = Some(res);
        }
        let res = last.unwrap();
        assert_eq!(&res.absorber, exp_abs, "absorber mismatch for {name}");
        assert_eq!(&res.merge, exp_merge, "merge mismatch for {name}");
        total_fold_us += best_us;
        println!(
            "  {:<30} {:>7.3} ms | absorber={:?}, merge={:?} (sat={}, concrete_rej={})",
            name,
            best_us as f64 / 1000.0,
            res.absorber,
            res.merge,
            res.sat_queries,
            res.concrete_rejections
        );
    }
    println!(
        "  TOTAL fold discovery suite:    {:>7.3} ms",
        total_fold_us as f64 / 1000.0
    );

    let bal = b(Op::Max, b(Op::SatSub, v("acc"), v("elem")), v("k"));
    let witness = steady_input(&bal, None, Some(&Absorber::ParamK))
        .ok_or("expected steady_input witness for BALANCE")?;
    assert_ne!(witness.0, witness.1);
    assert_eq!(witness.0.saturating_sub(witness.2).max(witness.1), witness.0);
    println!(
        "\nSteady witness for BALANCE: acc={}, k={}, elem={}",
        witness.0, witness.1, witness.2
    );

    // Optional live Bitwuzla Dual-Solver Consensus Admission & Non-Linearity Routing Benchmark!
    if let Some(py) = bitwuzla_py {
        println!("\n--- Dual-Solver Admission Gate (pare-bv-sat + Bitwuzla on raw .smt2) ---");
        let bz = BitwuzlaWorker::spawn_python(&py)?;
        let t_gate = Instant::now();
        let mut admitted_dual = 0usize;
        let mut admitted_drat = 0usize;
        for (label, orig, cand, guard) in &winning_theorems {
            let verdict = certify_equiv_consensus(orig, cand, guard, 32, &bz, 5000, true)?;
            match verdict {
                ConsensusVerdict::AdmittedDualUnsat {
                    smt2_sha256,
                    pare_us,
                    bitwuzla_us,
                    ..
                } => {
                    admitted_dual += 1;
                    println!(
                        "  [DUAL UNSAT] {:<36} pare={:>6.2} ms | bz={:>6.2} ms | sha256={}..",
                        label,
                        pare_us as f64 / 1000.0,
                        bitwuzla_us as f64 / 1000.0,
                        &smt2_sha256[..12]
                    );
                }
                ConsensusVerdict::AdmittedDratFallback {
                    smt2_sha256,
                    pare_us,
                    bitwuzla_us,
                    ..
                } => {
                    admitted_drat += 1;
                    println!(
                        "  [DRAT FALLB] {:<36} pare+drat={:>6.2} ms | bz=TO({:.0}ms) | sha256={}..",
                        label,
                        pare_us as f64 / 1000.0,
                        bitwuzla_us as f64 / 1000.0,
                        &smt2_sha256[..12]
                    );
                }
                other => {
                    return Err(format!("unexpected verdict for {label}: {other:?}"));
                }
            }
        }
        println!(
            "  Admission gate total ({admitted_dual} dual-UNSAT, {admitted_drat} DRAT-fallback): {:.2} ms",
            t_gate.elapsed().as_micros() as f64 / 1000.0
        );

        println!("\n--- Smart Non-Linearity Routing Demo (BitwuzlaFirst vs PareFirst) ---");
        // 1. Non-linear 32-bit Euclidean division identity: (x / 3) * 3 + (x % 3) == x -> BitwuzlaFirst!
        let div_recon = b(
            Op::Add,
            b(Op::Mul, b(Op::UDiv, v("x"), lit(3)), lit(3)),
            b(Op::URem, v("x"), lit(3)),
        );
        let (r1, d1, w1, us1) =
            search_equiv_routed(&div_recon, &v("x"), &Guard::Always, 32, Some(&bz), 5000)?;
        println!(
            "  u32 (x/3)*3 + (x%3) == x       route={:?} ({}) | solver={} | {:?} in {:.2} ms",
            d1.route,
            d1.reason,
            w1,
            r1,
            us1 as f64 / 1000.0
        );

        // 1b. Non-linear 16-bit magic-multiplier division: x / 3 == (zext32(x) * 0xAAAB) >> 17 -> BitwuzlaFirst!
        let div3_16 = b(Op::UDiv, v("x"), lit(3));
        let magic3_16 = Expr::zero_ext(
            1,
            Expr::extract(31, 17, b(Op::Mul, Expr::zero_ext(16, v("x")), lit(0xAAAB))),
        );
        let (r1b, d1b, w1b, us1b) =
            search_equiv_routed(&div3_16, &magic3_16, &Guard::Always, 16, Some(&bz), 5000)?;
        println!(
            "  u16 x/3 == magic_mul(x)        route={:?} ({}) | solver={} | {:?} in {:.2} ms",
            d1b.route,
            d1b.reason,
            w1b,
            r1b,
            us1b as f64 / 1000.0
        );

        // 2. Pare's test_pare_poly_rattle.py naive wrapping /6 counterexample!
        //    naive = (n * (n - 1) * (2*n - 1)) / 6  vs  correct = (n >> 1) * ((n - 1) | 1) * (2*n - 1) * 0xAAAAAAAB
        let n = v("n");
        let n_m1 = b(Op::Sub, n.clone(), lit(1));
        let two_n_m1 = b(Op::Sub, b(Op::Mul, lit(2), n.clone()), lit(1));
        let naive = b(
            Op::UDiv,
            b(Op::Mul, b(Op::Mul, n.clone(), n_m1.clone()), two_n_m1.clone()),
            lit(6),
        );
        let correct = b(
            Op::Mul,
            b(
                Op::Mul,
                b(Op::Mul, b(Op::Shr, n.clone(), lit(1)), b(Op::Or, n_m1, lit(1))),
                two_n_m1,
            ),
            lit(0xAAAA_AAAB),
        );
        let (r2, d2, w2, us2) =
            search_equiv_routed(&naive, &correct, &Guard::Always, 32, Some(&bz), 5000)?;
        println!(
            "  poly sum-of-squares /6 trap    route={:?} ({}) | solver={} | {} in {:.3} ms",
            d2.route,
            d2.reason,
            w2,
            if matches!(r2, BvResult::Sat(_)) { "SAT (counterexample!)" } else { "UNSAT" },
            us2 as f64 / 1000.0
        );

        // 3. Standard Pare blend -> routed to PareFirst!
        let blend_orig = b(
            Op::Or,
            b(Op::And, v("dst"), b(Op::Xor, v("k"), lit(MASK32))),
            b(Op::And, v("src"), v("k")),
        );
        let blend_opt = b(
            Op::Xor,
            v("dst"),
            b(Op::And, v("k"), b(Op::Xor, v("dst"), v("src"))),
        );
        let (r3, d3, w3, us3) =
            search_equiv_routed(&blend_orig, &blend_opt, &Guard::Always, 32, Some(&bz), 5000)?;
        println!(
            "  pare blend mux->xor            route={:?} ({}) | solver={} | {:?} in {:.2} ms",
            d3.route,
            d3.reason,
            w3,
            r3,
            us3 as f64 / 1000.0
        );
    }

    Ok(())
}
