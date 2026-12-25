# pare-bv-sat

A **zero-dependency, pure-Rust incremental `QF_BV` bit-blaster + FRAIG SAT-sweeper + CDCL SAT solver** built for [UnUnDefined/pare](https://github.com/UnUnDefined/pare), supporting both **Pare Loop IR v2** and **`pare_x86_core` flat SSA SMT-LIB2** (arbitrary bit-widths `1..=4096+` including 128-bit XMM and 256-bit YMM SIMD registers).

## Architecture

- **Incremental CDCL core (`src/sat.rs`)**: flat `u32` literals, contiguous clause literal pool, 2-watched literals with blocking literals & inline zero-allocation binary clauses, 1-UIP conflict analysis with recursive minimization, EVSIDS intrusive binary max-heap, phase saving, Luby restarts, LBD clause reduction, and real wall-clock `Instant` deadline cancellation (`timeout_ms`).
- **Hash-consed AXIG + GF(2) XOR Cones + FRAIG Sweeping (`src/aig.rs`)**:
  - Native `And`, `Xor`, and `Ite` gates with 2-level structural hashing and ITE consensus clauses.
  - **GF(2) linear XOR-cone canonicalization**: automatically flattens, sorts, and cancels duplicate parity terms ($x \oplus x = 0$) across arbitrary XOR tree schedules (collapsing CRC / GF(2) / SIMD shuffle miters before SAT starts).
  - **Built-in FRAIG / SAT-sweeping (`fraig_sweep_and_solve`)**: 256-bit parallel random simulation + bottom-up short-conflict equivalence proving + dynamic 64-bit counterexample refinement to collapse structurally similar `old_x86 == new_x86` SIMD miters.
- **Arbitrary-width `QF_BV` engine (`src/bv.rs`)**: `1..=4096+` bit widths, arbitrary-precision decimal/hex/binary constants (`(_ bvN W)`, `#x...`, `#b...`), Wallace/CSA multipliers, zero-gate `extract`/`concat`/`zero_extend`/`sign_extend`/`repeat`/`rotate_left`/`rotate_right`, exact `bvudiv`/`bvurem`/`bvsdiv`/`bvsrem`, and strict SMT-LIB2 shift semantics (`bvshl`/`bvlshr`/`bvashr` overflow to `0` / sign-fill when `shift >= width`).
- **Zero-dependency `QF_BV` SMT-LIB2 reader (`src/smt2_parser.rs`)**: iterative (stack-safe) parser tailored for `pare_x86_core/solver.py`'s flat SSA `(define-fun tK () ...)` format plus `|quoted|` symbols, `let` bindings, n-ary ops, arbitrary-width `"0x..."` hex model extraction, and graceful `unknown` reporting on unsupported theories (e.g. `QF_ABV` arrays).
- **Exact mod-$2^w$ commutative-ring normalizer (`src/ring.rs`)** + **independent RUP/DRAT proof verifier (`src/drat.rs`)** + **raw SMT-LIB2 exporter & SHA-256 pinning (`src/smt2.rs`)** + **smart non-linearity router & Bitwuzla dual-solver consensus harness (`src/consensus.rs`)**.
- **Zero-dependency JSON / NDJSON CLI (`src/json_cli.rs`) + Python bridge (`python/pare_bv_sat.py`)**.

## Benchmarks

### 256-bit SIMD & GF(2) `QF_BV` SMT-LIB2 Miters (`solve_smt2`)

| 256-bit Miter | Z3 `4.16.0` | Bitwuzla `0.11.1` | `pare-bv-sat` (noFRAIG) | `pare-bv-sat` (FRAIG) | FRAIG Merges |
|---|---:|---:|---:|---:|---:|
| `256b_ymm_8x32_sat_miter` | 3,653.40 ms | 2,961.77 ms | 999.56 ms | **100.77 ms** | `504 + 8c` |
| `256b_crc_xor_tree_miter` | *TO (10s)* | *TO (10s)* | **62.84 ms** | **69.53 ms** | GF(2) pre-SAT |
| `256b_avx2_32x8_hex_codec` | 77.77 ms | **4.18 ms** | 10.04 ms | **7.32 ms** | `160 + 32c` |
| `256b_2stage_sat_blend` | 417.96 ms | 1,040.74 ms | 453.67 ms | **174.67 ms** | `512` |

### Pare Loop IR v2 Superopt & Fold Discovery Suites

| Suite | Z3 `4.16.0` | Bitwuzla `0.11.1` | `pare-bv-sat` | Speedup vs. Z3 / Bitwuzla |
|---|---:|---:|---:|---:|
| Superoptimizer (7 cases) | 6,901.97 ms | 2,496.95 ms | **183–305 ms** | **22–38× / 8–14×** |
| Fold Discovery (7 cases) | 5,409.52 ms | 13,777.56 ms *(1 timeout)* | **695–1,034 ms** | **5–8× / 13–20×** |
| Parallel Dual-UNSAT Admission (18 winning theorems) | — | — | **149.39 ms** (`pare-bv-sat` + Bitwuzla) | 18/18 dual-UNSAT |

## Quick Start

```sh
cargo build --release
cargo test --release

# Built-in Pare benchmark suite
./target/release/pare-bv-sat --iters 5

# Live parallel Bitwuzla dual-solver consensus & non-linearity routing
./target/release/pare-bv-sat --iters 5 --bitwuzla /path/to/python-with-bitwuzla
```

## Persistent NDJSON Server (`--serve`) & `solve_smt2`

```python
from python.pare_bv_sat import PareBvSatClient

with PareBvSatClient("./target/release/pare-bv-sat") as client:
    res = client.solve_smt2(
        smt2_text,          # flat SSA SMT-LIB2 from pare_x86_core/solver.py
        timeout_ms=15000,   # real wall-clock deadline inside CDCL + FRAIG
        produce_model=True, # returns "0x..." hex strings for arbitrary-width BVs
        fraig=True,         # AXIG FRAIG SAT-sweeping
    )
    # -> {"ok": true, "status": "unsat"|"sat"|"unknown", "elapsed_ms": ..., "fraig_merges": ..., "model": {...}}
```

### Supported JSON Commands (`--json` / `--serve`)
- `{"cmd": "solve_smt2", "smt2": "...", "timeout_ms": 15000, "produce_model": true, "fraig": true}`
- `{"cmd": "prove_equiv", "orig": ..., "cand": ..., "guard": ..., "width": 32, "drat": false, "consensus": false, "allow_drat_fallback": false, "emit_smt2": false, "timeout_ms": 5000}`
- `{"cmd": "superoptimize", "expr": ..., "roles": ["dst", "src", "k"], "cegis_rounds": 4, "drat": false, "consensus": false}`
- `{"cmd": "discover_fold", "step": ..., "drat": false}`
- `{"cmd": "steady_input", "step": ..., "init": null, "stop": "k"}`
- `{"cmd": "export_smt2", "orig": ..., "cand": ..., "guard": ..., "width": 32}`
- `{"cmd": "classify", "orig": ..., "cand": ..., "width": 32}`
- `{"cmd": "ping"}`

## License

Apache-2.0
