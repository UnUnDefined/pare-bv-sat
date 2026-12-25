# pare-bv-sat

A **zero-dependency, pure-Rust incremental `QF_BV` bit-blaster + FRAIG SAT-sweeper + CDCL SAT solver** built for [UnUnDefined/pare](https://github.com/UnUnDefined/pare), supporting both **Pare Loop IR v2** and **`pare_x86_core` flat SSA SMT-LIB2** (arbitrary bit-widths `1..=4096+` including 128-bit XMM and 256-bit YMM SIMD registers).

## Architecture

- **Incremental CDCL core (`src/sat.rs`)**: flat `u32` literals, contiguous clause literal pool, 2-watched literals with blocking literals & inline zero-allocation binary clauses, 1-UIP conflict analysis with recursive minimization, EVSIDS intrusive binary max-heap, phase saving, Luby restarts, LBD clause reduction, and real wall-clock `Instant` deadline cancellation (`timeout_ms`).
- **Hash-consed AXIG + x86-64 SIMD/GF(2) Engine + Parallel COI FRAIG Sweeping (`src/aig.rs`)**:
  - Native `And`, `Xor`, and `Ite` gates with 2-level structural hashing, symmetric `full_adder` canonicalization, O(1) 1-level ITE cofactoring (for x86 `PSHUFB` / `VPBLENDVB` / `CMOV` mux trees), and ITE consensus clauses.
  - **O(N) 512-leaf GF(2) linear XOR-cone canonicalization**: automatically flattens, sorts, and cancels duplicate parity terms ($x \oplus x = 0$) across arbitrary XOR tree schedules (collapsing `PCLMULQDQ` / `GF2P8AFFINEQB` / CRC32 parity miters before SAT starts).
  - **x86-64 Parallel COI Lane Miter Decomposition + Fast-SAT Edge Simulation (`coi_partition_and_solve`)**: runs 256-pattern simulation seeded with x86-64 edge bytes (`0x00`, `0xFF`, `0x80`, `0x7F`, `0x55`, `0xAA`, `0x0F`, `0x01`) for instant counterexample detection, then partitions `(distinct old_ymm new_ymm)` into disjoint SIMD lane cones and FRAIG-sweeps them in parallel across CPU cores.
- **Arbitrary-width `QF_BV` engine (`src/bv.rs`)**: `1..=4096+` bit widths, arbitrary-precision decimal/hex/binary constants (`(_ bvN W)`, `#x...`, `#b...`), commutative Wallace/CSA multipliers with **exact mod-$2^w$ Baugh–Wooley sign-extension compression** (2×–4× fewer gates on x86 `PMADDWD`, `PMADDUBSW`, and `IMUL`), zero-gate `extract`/`concat`/`zero_extend`/`sign_extend`/`repeat`/`rotate_left`/`rotate_right`, exact `bvudiv`/`bvurem`/`bvsdiv`/`bvsrem`, and strict SMT-LIB2 shift semantics (`bvshl`/`bvlshr`/`bvashr` overflow to `0` / sign-fill when `shift >= width`).
- **Zero-dependency `QF_BV` SMT-LIB2 reader (`src/smt2_parser.rs`)**: iterative (stack-safe) parser tailored for `pare_x86_core/solver.py`'s flat SSA `(define-fun tK () ...)` format plus `|quoted|` symbols, `let` bindings, n-ary ops, arbitrary-width `"0x..."` hex model extraction, **lazy `(set-logic QF_AUFBV)` / `QF_ABV` / `QF_UFBV` acceptance** (rejecting cleanly only if an actual `Array` sort or non-nullary UF appears), **AST-level backward dead-flag / dead-SSA slicing before bit-blasting**, and **untrusted bottom-up cut-lemma discovery (`emit_cuts: true`)** so a second independent solver (Bitwuzla / Yices2) can prove hard miters inductively with zero TCB weakening.
- **Exact mod-$2^w$ commutative-ring normalizer (`src/ring.rs`)** + **independent RUP/DRAT proof verifier (`src/drat.rs`)** + **raw SMT-LIB2 exporter & SHA-256 pinning (`src/smt2.rs`)** + **smart non-linearity router & Bitwuzla dual-solver consensus harness (`src/consensus.rs`)**.
- **Zero-dependency JSON / NDJSON CLI (`src/json_cli.rs`) + Python bridge (`python/pare_bv_sat.py`)** with `--threads N` / per-request `max_threads` control (`1` = zero-spawn sequential COI lanes for outer multi-worker pools).

## Benchmarks

### x86-64 128/256-bit SIMD & GF(2) `QF_BV` SMT-LIB2 Miters (`solve_smt2`)

| x86-64 Miter | Result | Z3 `4.16.0` | Bitwuzla `0.11.1` | `pare-bv-sat` | Speedup vs. Z3 / Bitwuzla |
|---|---|---:|---:|---:|---:|
| `256b_ymm_8x32_sat_miter` | `unsat` | 3,545.50 ms | 3,105.72 ms | **34.56 ms** | **103× / 90×** |
| `256b_crc_xor_tree_miter` | `unsat` | *TO (10s)* | *TO (10s)* | **15.34 ms** | **>650× / >650×** |
| `256b_avx2_32x8_hex_codec` | `unsat` | 77.57 ms | 4.31 ms | **2.92 ms** | **27× / 1.5×** |
| `256b_2stage_sat_blend` | `unsat` | 412.20 ms | 1,063.96 ms | **33.66 ms** | **12× / 32×** |
| `256b_vpshufb_hex_lut` | `unsat` | 40.63 ms | 23.38 ms | **3.36 ms** | **12× / 7.0×** |
| `128b_pclmul_gf2_fold` | `unsat` | *TO (10s)* | *TO (10s)* | **19.16 ms** | **>520× / >520×** |
| `128b_pmaddwd_dot` | `unsat` | 3.23 ms | **1.21 ms** | 4.80 ms | Baugh–Wooley + COI |
| `256b_avx2_buggy_lane_sat` | `sat` | 465.71 ms | 21.61 ms | **3.18 ms** | **146× / 6.8×** |

### Untrusted Cut-Lemma Handoff (Zero-Trust Dual-Solver Speedup for Bitwuzla)

| 256-bit SIMD Miter | Monolithic Bitwuzla | `pare-bv-sat` (`emit_cuts`) | Emitted Cuts | Cut-Guided Bitwuzla | Bitwuzla Speedup |
|---|---:|---:|---:|---:|---:|
| `256b_ymm_8x32_sat_miter` | 3,046.31 ms | 36.67 ms | 24 | **733.67 ms** | **4.2×** |
| `256b_2stage_sat_blend` | 1,041.68 ms | 26.43 ms | 16 | **335.92 ms** | **3.1×** |

### Pare Loop IR v2 Superopt & Fold Discovery Suites

| Suite | Z3 `4.16.0` | Bitwuzla `0.11.1` | `pare-bv-sat` | Speedup vs. Z3 / Bitwuzla |
|---|---:|---:|---:|---:|
| Superoptimizer (7 cases) | 6,901.97 ms | 2,496.95 ms | **183–233 ms** | **30–38× / 11–14×** |
| Fold Discovery (7 cases) | 5,409.52 ms | 13,777.56 ms *(1 timeout)* | **695–778 ms** | **7–8× / 18–20×** |
| Parallel Dual-UNSAT Admission (18 winning theorems) | — | — | **149.39 ms** (`pare-bv-sat` + Bitwuzla) | 18/18 dual-UNSAT |

## Quick Start

```sh
cargo build --release
cargo test --release

# Built-in Pare benchmark suite
./target/release/pare-bv-sat --iters 5

# Persistent NDJSON server pinned to 1 COI thread per worker (for multi-worker Pare pools)
./target/release/pare-bv-sat --serve --threads 1
```

## Persistent NDJSON Server (`--serve`) & `solve_smt2`

```python
from python.pare_bv_sat import PareBvSatClient

with PareBvSatClient("./target/release/pare-bv-sat", threads=1) as client:
    res = client.solve_smt2(
        smt2_text,          # flat SSA SMT-LIB2 from pare_x86_core/solver.py (QF_BV or pure QF_AUFBV)
        timeout_ms=15000,   # real wall-clock deadline inside CDCL + FRAIG
        produce_model=True, # returns "0x..." hex strings for arbitrary-width BVs
        fraig=True,         # AXIG FRAIG SAT-sweeping + COI lane decomposition
        emit_cuts=True,     # optional bottom-up untrusted cut lemmas for Bitwuzla/Yices2
        max_threads=1,      # optional per-request thread cap (0 = auto up to 8)
    )
    # -> {"ok": true, "status": "unsat"|"sat"|"unknown", "dead_defs_sliced": ..., "cuts": [...], "model": {...}}
```

### Supported JSON Commands (`--json` / `--serve`)
- `{"cmd": "solve_smt2", "smt2": "...", "timeout_ms": 15000, "produce_model": true, "fraig": true, "emit_cuts": false, "max_threads": 0}`
- `{"cmd": "prove_equiv", "orig": ..., "cand": ..., "guard": ..., "width": 32, "drat": false, "consensus": false, "allow_drat_fallback": false, "emit_smt2": false, "timeout_ms": 5000}`
- `{"cmd": "superoptimize", "expr": ..., "roles": ["dst", "src", "k"], "cegis_rounds": 4, "drat": false, "consensus": false}`
- `{"cmd": "discover_fold", "step": ..., "drat": false}`
- `{"cmd": "steady_input", "step": ..., "init": null, "stop": "k"}`
- `{"cmd": "export_smt2", "orig": ..., "cand": ..., "guard": ..., "width": 32}`
- `{"cmd": "classify", "orig": ..., "cand": ..., "width": 32}`
- `{"cmd": "ping"}`

## License

Apache-2.0
