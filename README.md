# pare-bv-sat

A **zero-dependency, pure-Rust incremental `QF_BV` bit-blaster + CDCL SAT solver** built specifically for [Pare](https://github.com/UnUnDefined/pare)'s loop superoptimizer and reduction-law discovery workloads, with:

- **High-speed incremental CDCL core (`src/sat.rs`)**: flat `u32` literals, contiguous clause pool, 2-watched literals with blocking literals & inline zero-allocation binary clauses, 1-UIP conflict analysis with recursive minimization, EVSIDS intrusive binary max-heap, phase saving, Luby restarts, and LBD clause reduction.
- **Hash-consed And-Xor-Ite Graph (`src/aig.rs`)**: native `And`, `Xor`, and `Ite` gates with 2-level structural hashing and incremental Tseitin encoding.
- **Mixed-width `QF_BV` engine (`src/bv.rs`)**: all 14 Pare Loop IR v2 ops (`add`, `sub`, `mul`, `and`, `or`, `xor`, `shl`, `shr`, `min`, `max`, `sat_add`, `sat_sub`, `eq`, `uge`) plus zero-gate `extract`, `concat`, `zext`, `sext`, and `udiv`, `urem`, `ashr`, `slt`.
- **Exact mod-$2^w$ commutative-ring normalizer (`src/ring.rs`)**: proves distributivity, associativity, and additive cancellation in microseconds before bit-blasting.
- **Independent RUP/DRAT proof verifier (`src/drat.rs`)**: ~130-line standalone checker certifying `UNSAT` proofs independently of the CDCL core.
- **Raw SMT-LIB v2 exporter + SHA-256 pinning (`src/smt2.rs`)**: exports directly from un-normalized IR so an external solver independently checks every layer.
- **Smart non-linearity router + Bitwuzla dual-solver consensus harness (`src/consensus.rs`)**:
  - Routes standard Pare queries (`PareFirst`) to `pare-bv-sat` and deeply non-linear queries (`BitwuzlaFirst`: non-power-of-two `udiv`/`urem`, symbolic `mul` under comparisons/saturating/shifts, 64-bit symbolic `mul`, large ASTs) to Bitwuzla first.
  - Runs `pare-bv-sat` and a persistent Bitwuzla worker **in parallel** at certificate admission, with fail-closed disagreement alarms and optional DRAT fallback on Bitwuzla timeouts.
- **Zero-dependency JSON / NDJSON CLI (`src/json_cli.rs`) + Python bridge (`python/pare_bv_sat.py`)**.

## Benchmarks (Pare Superopt & Fold Discovery Suites)

Measured on the 14 benchmark cases from Pare's `tools/test_pare_superopt.py` and `tools/test_fold_search.py`:

| Suite | Z3 `4.16.0` | Bitwuzla `0.11.1` | `pare-bv-sat` | Speedup vs. Z3 / Bitwuzla |
|---|---:|---:|---:|---:|
| Superoptimizer (7 cases) | 6,901.97 ms | 2,496.95 ms | **183–305 ms** | **22–38× / 8–14×** |
| Fold Discovery (7 cases) | 5,409.52 ms | 13,777.56 ms *(1 timeout)* | **695–1,034 ms** | **5–8× / 13–20×** |
| Parallel Dual-UNSAT Admission (18 winning theorems) | — | — | **149.39 ms** (`pare-bv-sat` + Bitwuzla) | 18/18 dual-UNSAT |

## Quick Start

```sh
cargo build --release
cargo test --release

# Run built-in Pare benchmark suite
./target/release/pare-bv-sat --iters 5

# Run with independent DRAT proof checking
./target/release/pare-bv-sat --drat

# Run with live parallel Bitwuzla dual-solver consensus & non-linearity routing
./target/release/pare-bv-sat --iters 5 --bitwuzla /path/to/python-with-bitwuzla
```

## JSON CLI Usage

### One-shot (`--json`)
```sh
echo '{"cmd":"superoptimize","expr":["max","dst",["shr",["sat_sub","src","k"],3]],"roles":["dst","src","k"]}' \
  | ./target/release/pare-bv-sat --json
```

### Persistent NDJSON server (`--serve`) via Python bridge
```python
import sys
from python.pare_bv_sat import PareBvSatClient

with PareBvSatClient("./target/release/pare-bv-sat", bitwuzla_py=sys.executable) as client:
    # Fast superoptimization + parallel Bitwuzla dual-UNSAT admission on every winner
    res = client.superoptimize(
        ["max", "dst", ["shr", ["sat_sub", "src", "k"], 3]],
        ["dst", "src", "k"],
        consensus=True,
    )
    print(res["best"], res["guards"], res["admission"])

    # Fold discovery
    fold = client.discover_fold(["max", ["sat_sub", "acc", "elem"], "k"])
    print(fold["absorber"], fold["merge"])  # "k", "sat_add"

    # Smart non-linearity routing (automatically sends udiv/urem to BitwuzlaFirst!)
    div = client.prove_equiv(
        ["add", ["mul", ["udiv", "x", 3], 3], ["urem", "x", 3]],
        "x",
        width=32,
    )
    print(div["route"], div["solver"], div["status"])  # bitwuzla_first, bitwuzla, unsat
```

### Supported JSON Commands
- `{"cmd": "ping"}`
- `{"cmd": "classify", "orig": ..., "cand": ..., "width": 32}`
- `{"cmd": "export_smt2", "orig": ..., "cand": ..., "guard": ..., "width": 32}`
- `{"cmd": "prove_equiv", "orig": ..., "cand": ..., "guard": ..., "width": 32, "drat": false, "consensus": false, "emit_smt2": false, "timeout_ms": 5000}`
- `{"cmd": "superoptimize", "expr": ..., "roles": ["dst", "src", "k"], "cegis_rounds": 4, "drat": false, "consensus": false}`
- `{"cmd": "discover_fold", "step": ..., "drat": false}`
- `{"cmd": "steady_input", "step": ..., "init": null, "stop": "k"}`

## License

Apache-2.0
