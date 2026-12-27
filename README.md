# pare-bv-sat

A **zero-dependency, pure-Rust incremental `QF_BV` bit-blaster + FRAIG SAT-sweeper + CDCL SAT solver** built for [UnUnDefined/pare](https://github.com/UnUnDefined/pare), supporting both **Pare Loop IR v2** and **`pare_x86_core` flat SSA SMT-LIB2** (arbitrary bit-widths `1..=4096+` including 128-bit XMM and 256-bit YMM SIMD registers).

## Architecture

- **Incremental CDCL core (`src/sat.rs`)**: flat `u32` literals, contiguous clause literal pool, 2-watched literals with blocking literals & zero-allocation short-clause (`<= 4` lits) / binary paths, 1-UIP conflict analysis with recursive minimization, EVSIDS intrusive binary max-heap with **BFS cone-focused variable boosting (`focus_vars`)** for incremental FRAIG checks, **Glucose fast/slow LBD EMA restarts alternating focused & stable modes**, **target-phase saving & periodic rephasing**, **DRAT-sound root-level failed-literal probing**, LBD clause reduction, and real wall-clock `Instant` deadline cancellation (`timeout_ms`).
- **Hash-consed AXIG + x86-64 SIMD/GF(2) Engine + Exhaustive 256-bit Evaluator + Parallel COI FRAIG Sweeping (`src/aig.rs`)**:
  - Native `And`, `Xor`, and `Ite` gates with 2-level structural hashing, **O(1) De Morgan MUX (`(c & x) | (!c & y)`) & XOR-blend (`a ^ (m & (a ^ b))`) → `Ite` canonicalization**, canonical sorted `majority3`/`full_adder` carry-chain sharing across `bvult`/`bvuge`/`bvsub` (zero duplicate borrow chains on Rust `saturating_sub`), O(1) 1-level ITE cofactoring (for x86 `PSHUFB` / `VPBLENDVB` / `CMOV` mux trees), and ITE consensus clauses.
  - **256-bit bit-sliced exact exhaustive evaluator (`try_exhaustive_eval_256`)**: solves any pure-`QF_BV` cone with `<= 24` reachable free input bits (e.g. 16-bit magic-constant division in **`1.68 ms` / `429×` vs Bitwuzla / `2,908×` vs Z3**, or `3×8`-bit YCbCr miters) with zero SAT conflicts and exact verified counterexample extraction.
  - **Early cheap CDCL probe (`<= 300` conflicts / `<= 2 ms`)** before FRAIG on single-cone queries (catches easy `sat` outliers in `< 6 ms` instead of burning FRAIG time), plus **lifted multiplier-free FRAIG budget** (`12,000` checks / `1.2 s`) for deep 128-bit `bvadd`+`ite` chains.
  - **O(N) 512-leaf GF(2) linear XOR-cone canonicalization**: automatically flattens, sorts, and cancels duplicate parity terms ($x \oplus x = 0$) across arbitrary XOR tree schedules (collapsing `PCLMULQDQ` / `GF2P8AFFINEQB` / CRC32 parity miters before SAT starts).
  - **x86-64 Parallel COI Lane Miter Decomposition + Fast-SAT Edge Simulation (`coi_partition_and_solve_mt`)**: runs 256-pattern simulation seeded with x86-64 edge bytes (`0x00`, `0xFF`, `0x80`, `0x7F`, `0x55`, `0xAA`, `0x0F`, `0x01`) for instant counterexample detection, then partitions `(distinct old_ymm new_ymm)` into disjoint SIMD lane cones and FRAIG-sweeps them in parallel (or sequentially with `--threads 1`).
- **Exact 256-bit SMT-LIB2 Ring Normalizer + Algebraic CSE + Known-Bits + Multi-Limb Carry-Chain Coalescing + Division/Bounds Rules (`src/smt2_ring.rs`, `src/smt2_parser.rs`)**:
  - Exact mod-$2^w$ polynomial normalization up to 256 bits (`MAX_RING_TERMS = 256`) across `bvadd`/`bvsub`/`bvneg`/`bvnot` (`~x = -x - 1`), `bvmul` (with Boolean-atom idempotence $b^2 = b$), `bvshl`, exact non-overflowing `bvlshr`/`bvashr`, low-bit `extract(hi, 0)` homomorphism, `zero_extend`, exact `sign_extend` (`zext(x) + (2^W - 2^w) * sign`), and `ite` (`e + c*(t - e)`), plus **exact algebraic CSE (`RingTable::poly_canon`)** that unifies ring-equivalent sub-expressions (e.g. scalar vs. AVX2 negated-constant YCbCr before `bvashr(_, 20)`, or `min+sat_sub == a` before blending) in O(1) before Wallace bit-blasting or right-shifts!
  - **Word-level `bvudiv`/`bvurem`/`bvsdiv`/`bvsrem` quotient-remainder shortcuts** (`(a / b) * b → a - (a % b)` unconditionally even for `b == 0`, `(q * d + r) / d → q` under `d >= 1, r < d`, plus `(q, r)` memoization), plus **word-level `bvmul` operand cut proving** before Wallace multiplier bit-blasting.
  - Automatically gated off on large (`>= 100 KB`) pure-bitwise/XOR SIMD miters with zero `bvmul`/arrays/bounds to avoid metadata hashing overhead.
  - Exact unsigned interval & overflow-free monomial dominance pre-pass discharging x86-64 Family-5 64-bit pointer/page-safety no-wrap guards (`base + len <= page_end`, `bvult(base + len, base)`) in sub-millisecond time while preserving all bound constraints on SAT models.
- **Arbitrary-width `QF_BV` & Bounded `QF_AUFBV` engine (`src/bv.rs`, `src/smt2_parser.rs`)**: `1..=4096+` bit widths, arbitrary-precision decimal/hex/binary constants (`(_ bvN W)`, `#x...`, `#b...`), commutative Wallace/CSA multipliers with **exact mod-$2^w$ Baugh–Wooley sign-extension compression**, **sign-negation constant canonicalization (`x * (-c) → -(x * c)`) & narrow `sext` constant-mul folding**, zero-gate `extract`/`concat`/`zero_extend`/`sign_extend`/`repeat`/`rotate_left`/`rotate_right`, exact `bvudiv`/`bvurem`/`bvsdiv`/`bvsrem`/`bvsmod`, strict SMT-LIB2 shift semantics (`bvshl`/`bvlshr`/`bvashr`), and **bounded `QF_ABV`/`QF_UFBV`/`QF_AUFBV`** via read-over-write elimination (`RingPoly::diff_const` non-aliasing shortcut + conditional `ArrayVal::Ite`) and **lazy CEGAR Ackermannization** (`<= 64` sites; cleanly fails closed to `Unknown` on `> 64` sites, array extensionality `(= m1 m2)`, or non-BV/nested sorts).
- **Zero-dependency SMT-LIB2 reader, Incremental Sessions, & Guard Abduction (`src/smt2_parser.rs`)**:
  - Iterative (stack-safe) parser tailored for `pare_x86_core/solver.py`'s flat SSA format (`|quoted|` symbols, `let`, n-ary ops, `"0x..."` arbitrary-width hex models) with **AST-level backward dead-flag / dead-SSA slicing before bit-blasting**.
  - **Wave-leveled, coalesced, symbol-substituted cut plans (`emit_cuts: true` → `cut_plan`, up to 2,048 cuts)**: levels SSA cuts into topological dependency waves, coalesces narrow (`<= 16`-bit) independent AVX-512 byte cuts (`128 cuts → 17 steps`), and exposes **`coalesce_lane_group` / `coalesce_max_steps`** so subprocess-based 2nd solvers (Bitwuzla / Yices2) can also batch 2–4 independent `32`/`64`-bit lanes per wave step (`48 cuts → 13 steps`) with zero TCB weakening.
  - **Persistent incremental `push`/`pop`, `session_batch`, & `check_assumptions` (`Smt2Session`)**: parses and bit-blasts a shared `QF_BV`/`QF_AUFBV` base contract once and tests dozens–thousands of candidate assumptions reusing the AXIG, Tseitin variables, learned CDCL clauses, and learned theory congruence lemmas.
  - **Guard and invariant inference** in `src/smt2_parser/abduction.rs` checks entry feasibility, searches unary and relational unsigned guards, and proves loop safety by inductive predicate elimination.
- **Exact mod-$2^w$ Loop-IR ring normalizer (`src/ring.rs`)** + **independent RUP/DRAT proof verifier (`src/drat.rs`)** + **raw SMT-LIB2 exporter & SHA-256 pinning (`src/smt2.rs`)** + **smart non-linearity router & Bitwuzla dual-solver consensus harness (`src/consensus.rs`)**.
- **Zero-dependency JSON / NDJSON CLI (`src/json_cli.rs`) + Python bridge (`python/pare_bv_sat.py`)** with `--threads N` / per-request `max_threads` control.

## Benchmarks

### x86-64 128/256/512-bit SIMD, GF(2), Multi-Limb `MULX`/`ADCX`, Word-Level `bvmul`/`bvudiv`, & Bounds Miters (`solve_smt2`)

| x86-64 Miter | Result | Z3 `4.16.0` | Bitwuzla `0.11.1` | `pare-bv-sat` | Speedup vs. Z3 / Bitwuzla |
|---|---|---:|---:|---:|---:|
| `256b_ymm_8x32_sat_miter` | `unsat` | 3,589.42 ms | 3,185.63 ms | **18.43 ms** | **195× / 173×** |
| `256b_2stage_sat_blend` | `unsat` | 427.92 ms | 1,081.01 ms | **2.44 ms** | **175× / 443×** |
| `256b_crc_xor_tree_miter` | `unsat` | *TO (10s)* | *TO (10s)* | **17.14 ms** | **>580× / >580×** |
| `256b_avx2_32x8_hex_codec` | `unsat` | 81.02 ms | 4.24 ms | **6.31 ms** | **13× / 0.7×** |
| `256b_vpshufb_hex_lut` | `unsat` | 40.28 ms | 23.26 ms | **12.22 ms** | **3.3× / 1.9×** |
| `128b_pclmul_gf2_fold` | `unsat` | *TO (10s)* | *TO (10s)* | **16.75 ms** | **>590× / >590×** |
| `128b_mulx_adcx_2limb` | `unsat` | *TO (10s)* | *TO (10s)* | **25.19 ms** | **>397× / >397×** |
| `jpeg_ycbcr_6xmul_24b` | `unsat` | 20.78 ms | *TO (5s)* | **0.85 ms** | **24× / >5,800×** |
| `magic_div16_exh` (16-bit) | `unsat` | 4,885.34 ms | 720.88 ms | **1.68 ms** | **2,908× / 429×** |
| `div64_qr_ident` (`(a/b)*b+a%b`) | `unsat` | *TO (5s)* | *TO (5s)* | **7.35 ms** | **>680× / >680×** |
| `div32_euclid_bounds` | `unsat` | *TO (5s)* | *TO (5s)* | **0.98 ms** | **>5,100× / >5,100×** |
| `64b_wordcut_or_and_mul` | `unsat` | *TO (5s)* | 167.23 ms | **20.16 ms** | **>248× / 8.3×** |
| `64b_ashr_shl_sext_mul` | `unsat` | 18.19 ms | 88.18 ms | **3.13 ms** | **5.8× / 28.2×** |
| `64b_fam5_ptr_nowrap` | `unsat` | 26.01 ms | 2.41 ms | **0.14 ms** | **186× / 17×** |
| `early_sat_12stage_cone` | `sat` | 321.36 ms | 322.93 ms | **5.93 ms** | **54× / 54×** |
| `256b_avx2_buggy_lane_sat` | `sat` | 486.79 ms | 22.85 ms | **3.49 ms** | **139× / 6.5×** |

### Zero-Trust Dual-Solver `cut_plan` Handoff (256-bit AVX2 & 512-bit AVX-512)

| SIMD Miter | Monolithic Bitwuzla | `pare-bv-sat` (`emit_cuts`) | Cuts → Steps | Cut-Plan Bitwuzla (1T) | Bitwuzla Speedup |
|---|---:|---:|---:|---:|---:|
| `256b_ymm_8x32_sat_miter` | 3,150.22 ms | **18.43 ms** | 24 → 17 | **94.83 ms** | **33.2×** |
| `256b_2stage_sat_blend` | 1,059.02 ms | **2.44 ms** | 24 → 17 | **22.35 ms** | **47.4×** |
| `avx512_64x8_2stage` | 90.89 ms | **16.53 ms** | 128 → 17 | **53.48 ms** | **1.7×** *(7.5× fewer steps)* |
| `avx512_16x32_sat_miter` | *TO (5s)* | **63.25 ms** | 48 → 33 *(grp=1)* | **210.68 ms** | **>24×** *(rescued!)* |
| `avx512_16x32_3stage` | *TO (5s)* | **34.14 ms** | 48 → 13 *(grp=4)* | **39.49 ms** | **>126×** *(rescued!)* |

### Bounded `QF_ABV` / `QF_AUFBV`, `bvsmod`, Layer-1 Hints, Incremental Sessions, & Pare Loop IR v2

| Suite | Z3 `4.16.0` | Bitwuzla `0.11.1` | `pare-bv-sat` | Notes |
|---|---:|---:|---:|---|
| `qf_abv_memcpy8_row` (8-byte store/load) | 1.02 ms | 4.14 ms | **1.32 ms** | **3.1× vs BZ** |
| `qf_aufbv_mem_uf_crc` (store + UF) | 1.47 ms | 1.33 ms | **0.74 ms** | **2.0× vs Z3 / 1.8× vs BZ** |
| `check_assumptions` (50 `QF_AUFBV` hints) | 382.98 ms | 154.03 ms | **261.50 ms** | **1.5× vs Z3** |
| `abduce_guard` (64-bit pointer no-wrap) | — | — | **11.226 ms** | 114 incremental queries including entry feasibility |
| `session_batch` (2,048 queries on 1 shared DAG) | — | — | **1,134.52 ms** | **554 µs / query** |
| Superoptimizer (7 cases) | 6,901.97 ms | 2,496.95 ms | **203.16 ms** | **34× vs Z3 / 12× vs BZ** |
| Fold Discovery (7 cases) | 5,409.52 ms | 13,777.56 ms *(1 timeout)* | **654.56 ms** | **8.3× vs Z3 / 21× vs BZ** |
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

## Persistent NDJSON Server (`--serve`), `cut_plan`, & Layer-1 Hints

```python
from python.pare_bv_sat import PareBvSatClient

with PareBvSatClient("./target/release/pare-bv-sat", threads=1) as client:
    # 1. One-shot SMT-LIB2 (QF_BV + bounded QF_ABV/QF_UFBV/QF_AUFBV) with pruned cut_plan
    res = client.solve_smt2(
        smt2_text,          # flat SSA SMT-LIB2 (QF_BV or bounded QF_AUFBV)
        timeout_ms=15000,   # real wall-clock deadline inside CDCL + FRAIG
        produce_model=True, # returns "0x..." hex strings for arbitrary-width BVs
        fraig=True,         # AXIG FRAIG SAT-sweeping + COI lane decomposition
        emit_cuts=True,     # returns `cuts` + minimal self-contained `cut_plan` SMT-LIB2 scripts
        max_threads=1,      # optional per-request thread cap (0 = auto up to 8)
    )

    # 2. Layer-1 hint batch: test N candidate assumptions against one shared QF_AUFBV contract
    hints = client.check_assumptions(base_contract_smt2, [hint1, hint2, hint3], timeout_ms=5000)

    # 3. Synthesize the weakest sound entry precondition guard on a 1..=64-bit variable
    guard = client.abduce_guard(base_contract_smt2, "(bvult (bvadd base len) base)", "len", mode="ule")

    # 4. Persistent incremental session (parse base DAG once, run 2,048 queries in one batch!)
    sid = client.session_open(base_smt2)
    batch = client.session_batch(sid, ["(= s (_ bv0 32))", "(= s (_ bv1 32))"], timeout_ms=5000)
    client.session_close(sid)
```

### Supported JSON Commands (`--json` / `--serve`)
- `{"cmd": "solve_smt2", "smt2": "...", "timeout_ms": 15000, "produce_model": true, "fraig": true, "emit_cuts": false, "max_threads": 0}`
- `{"cmd": "check_assumptions", "smt2": "<shared QF_BV/QF_AUFBV base>", "queries": ["<cond_1>", ...], "timeout_ms": 5000, "produce_model": false}`
- `{"cmd": "abduce_guard", "smt2": "<base>", "bad": "<bad_cond>", "var": "<target_var>", "mode": "ule", "timeout_ms": 5000}`
- [`abduce_invariant` and relational `abduce_guard`](#track-e--guards-and-inductive-invariants)
- [Certified proof synthesis](#certified-proof-synthesis) for minimal sets, conditional facts, interpolation and weighted or split CEGIS
- [`cegis_synth`](#track-d--parameter-synthesis)
- `{"cmd": "session_open", "smt2": "<base decls/defs/asserts>"}`
- `{"cmd": "session_exec", "session_id": 1, "smt2": "(push 1)(assert ...)(check-sat)(pop 1)", "timeout_ms": 5000, "produce_model": false}`
- `{"cmd": "session_batch", "session_id": 1, "queries": ["...", ...], "timeout_ms": 5000, "produce_model": false}`
- `{"cmd": "session_close", "session_id": 1}`
- `{"cmd": "prove_equiv", "orig": ..., "cand": ..., "guard": ..., "width": 32, "drat": false, "consensus": false, "allow_drat_fallback": false, "emit_smt2": false, "timeout_ms": 5000}`
- `{"cmd": "superoptimize", "expr": ..., "roles": ["dst", "src", "k"], "cegis_rounds": 4, "drat": false, "consensus": false}`
- `{"cmd": "discover_fold", "step": ..., "drat": false}`
- `{"cmd": "steady_input", "step": ..., "init": null, "stop": "k"}`
- `{"cmd": "export_smt2", "orig": ..., "cand": ..., "guard": ..., "width": 32}`
- `{"cmd": "classify", "orig": ..., "cand": ..., "width": 32}`
- `{"cmd": "ping"}`

## Certified proof synthesis

Use `op` or `cmd` on a single JSON line. `ping` advertises `proof_synth_v1`,
`mus_mcs_v1`, `backbone_equiv_v1`, `craig_interpolate_v1` and
`cegis_cost_and_split_v1`. Examples below use the pure QF_BV fragment.
An SMT base accepts declarations, definitions, assertions and logic options.
A term is one expression, optionally wrapped in `(assert ...)`. Give each
named term a unique nonempty string `id`.

All four operations accept `timeout_ms` (default 15000, zero disables the
deadline), `emit_cert` (default false), `max_cert_bytes` (default 64 MiB)
and `cert_framing`. Time and proof bytes are shared across obligations.
Inspect `status` for discovery and `cert_status` for proof availability.
An unsupported theory, exhausted deadline or incomplete search can yield
`unknown`. A missing or failed certificate must never authorize a rewrite.

| Transport | Server | Where to find each proof and its input |
|---|---|---|
| `base64` (default) | `--serve` or `--serve-bin` | Decode `cert_b64` and `obligation_evbd_b64` |
| `binary` | `--serve-bin` | Use `cert_blob_index` and `obligation_evbd_blob_index` in the R frame |
| `memfd` | Linux `--serve-bin --sock-fd FD` | Use the same indices into `binary_blobs` and read each offset and length from the ECRT descriptor |

Each pair is a standard EVIS-CERT-v1 LRAT proof and EVBD v1 input for
`evis-cert-check INPUT.evbd PROOF.cert`. The checker establishes UNSAT
of that exact EVBD. A consumer must also match the obligation to its own
request and claimed result. The three extraction commands include the
refuted `obligation_smt2` term to conjoin with the caller's base. The
discovery algorithms, SAT models and SMT serialization stay untrusted.

### Minimal sets

```json
{"op":"extract_mus_mcs","smt2_base":"(declare-const x Bool)(declare-const y Bool)","goal_smt2":"(not (and x y))","assumptions":[{"id":"a","smt2":"x"},{"id":"b","smt2":"y"}],"mode":"both","max_mcs":4,"emit_cert":true}
```

Let H be the base conjoined with `goal_smt2` (default true). Supply a bad
state directly or negate a desired postcondition explicitly. The server
never implicitly negates the goal. `status` describes H with **all** soft
predicates enabled. `mode` is `mus`, `mcs` or `both` (default).
The limit `max_mcs` defaults to 4. Minimality is by set inclusion.
Enumeration order and minimum cardinality are unspecified.

* `mus_ids` is one minimal refutation of H when the full query is UNSAT.
  The solver traces failed assumptions, then checks each deletion.
  If H alone is inconsistent the core is empty. The primary proof refutes
  H conjoined with just the returned assumptions.
* `mcs_sets` lists minimal sets to **remove** so H and the retained
  assumptions become SAT. The example returns the core `["a","b"]`
  and corrections `["a"]` and `["b"]`. A satisfiable full query has
  the empty correction `[[]]`. An inconsistent H has no correction.
  For each nonempty correction R, the solver finds a model of the retained
  predicates K. A combined proof refutes H with the disjunction over
  corrections of `(and K (or R...))`. This proves every single restoration
  is impossible. Feasibility is a SAT check. No UNSAT proof is issued for
  a satisfiable full query.
* For fast-path exclusions, supply `relax_guards` in place of `assumptions`,
  using the same named objects. Here `mcs_sets` enumerates minimal sets
  of guards to **exclude**. Each returned set S satisfies
  `UNSAT(H and (and (not g) for g in S))`. A combined proof refutes the
  disjunction of these paths under H. `mus_ids` names one such set.
  This dual search keeps enumeration clauses in a separate selector solver.

For `both`, the primary proof is at the top level and the combined
restoration or exclusion proof is in `mcs_cert` when applicable. With
`mcs` alone the combined proof is at the top level.

### Conditional constants and equalities

```json
{"op":"extract_backbone_equiv","smt2_base":"(declare-const x (_ BitVec 8))(assert (bvule x #x0f))","terms":[{"id":"x","smt2":"x","width":8},{"id":"masked","smt2":"(bvand x #x0f)","width":8},{"id":"dead","smt2":"(bvugt x #x10)","width":0}],"emit_cert":true}
```

`probe_bits` and `probe_equiv` default to true. Width is inferred when
omitted. Bool accepts width 0 or 1 and compares as a single bit. For
a SAT base, `backbone` holds one record per probed term with `id`,
`known_zero_mask` and `known_one_mask` as unsigned hex strings, bit 0
at the right. `equiv_pairs` lists every equal pair of IDs. The example
forces the high nibble of x to zero, proves `dead` false and equates x
with `masked`. Disabled probes return empty lists. An UNSAT base returns
its refutation without vacuous facts.

Models of the path condition refine simulation signatures. SAT sweeping
checks remaining constant and equality candidates against that same base.
One proof excludes any violation of the masks or a representative equality
in any class. Equality within each class follows by transitivity.

### Craig interpolation

```json
{"op":"craig_interpolate","decls_smt2":"(declare-const x Bool)(declare-const u Bool)(declare-const v Bool)","a_smt2":"(and (or x u) (or x (not u)))","b_smt2":"(and (not x) v)","shared_vars":["x"],"emit_cert":true}
```

Put declarations and helpers in `decls_smt2`, with no assertions.
List the declared inputs shared by A and B in `shared_vars`. Omission
of a bit used on both sides of the proof is an error. A SAT pair returns
`counterexample`. An UNSAT pair returns `interpolant_smt2` (here `x`).
Only allowed primary inputs can become free variables. Local definitions
and Tseitin gates have no place in the interface.

The two CNF partitions share primary inputs and have disjoint auxiliaries.
LRAT unit propagation hints are replayed backwards from each conflict.
McMillan labeling projects A clauses onto shared literals, labels B
clauses true and combines antecedents by OR for A-local pivots or AND
otherwise. Structural hashing, constant folding and local SMT `let`
bindings keep the result a DAG. The server checks the serialized term
even without certification. `cert_a` refutes A and the negated interpolant.
`cert_b` separately refutes the interpolant and B.

### Weighted CEGIS and branchless splits

```json
{"op":"cegis_synth","params":[["op",2]],"inputs":[["x",8]],"sketch_smt2":"(ite (= op #b11) #x00 x)","spec_smt2":"x","op_costs":[9,5,3,1],"optimize_cost":true,"emit_cert":true}
{"op":"cegis_synth","params":[["k",8]],"inputs":[["x",8]],"sketch_smt2":"(bvadd x k)","spec_smt2":"(bvadd x (ite (bvslt x #x00) #x17 #x01))","allow_branchless_split":true,"split_predicates":["(bvslt x #x00)"],"emit_cert":true}
```

The original CEGIS fields and defaults still apply. Enable `optimize_cost`
and supply nonnegative integer penalties in `op_costs`, `candidate_costs`
or both. Each accepts any of the following forms. All penalties add.
Their sum must fit a u64 and unspecified values cost zero.

| Form | Meaning |
|---|---|
| `[9,5,3,1]` or `{"0":9,"1":5,"2":3,"3":1}` | Index by `op`, `opcode` or the sole parameter |
| `{"mode":{"0":2,"1":7},"use_mul":4}` | Named value table plus a penalty when a Bool is true or a word is nonzero |
| `[{"smt2":"(= op #b10)","cost":3}]` | Charge for any true parameter-only Boolean predicate |

After each universal success the solver adds a strict upper bound to the
same incremental synthesis session. The example returns opcode 2 at
cost 3. A verified incumbent survives a round or time limit with
`optimal:false`. `optimal:true` requires zero cost or an UNSAT result
for the cheaper search. The primary certificate proves universal validity.
For a positive optimum, inspect the separate `cert_optimal.cert_status`
and proof of infeasibility below that cost. Its `optimality_inputs` rows
are concrete examples in input order. A cheaper universal solution would
have to work on all those rows. Zero is already the nonnegative lower bound.

`allow_branchless_split` retries an infeasible straight-line sketch with
two parameter vectors and one predicate selector. This requires an
input-only spec and precondition. Each arm obeys `param_constraints_smt2`.
Provide `split_predicates` as Boolean expressions or objects with `smt2`.
The default grammar tests Boolean inputs, word equality to zero and
individual bits. The selector and both arms share counterexamples.
`max_rounds` applies per sketch family and both use one timeout.
The split cost is the sum of the two arm costs. Optimization covers the
first feasible family. On success, `split` contains `cond_smt2`,
`params_true` and `params_false` in place of a single `params` map.
One proof covers the complete ITE over all inputs satisfying the precondition.

## Track D • Parameter synthesis

`cegis_synth` finds one assignment to the parameters that works for every input satisfying the precondition. For example, find a mask that adds one to any even byte using OR.

```json
{"cmd":"cegis_synth","params":[["m",8]],"inputs":[["x",8]],"spec_smt2":"(bvadd x #x01)","sketch_smt2":"(bvor x m)","precond_smt2":"(= (bvand x #x01) #x00)","param_constraints_smt2":"(distinct m #x00)"}
```

```python
from pare_bv_sat import PareBvSatClient

with PareBvSatClient() as client:
    result = client.cegis_synth(
        [("m", 8)], [("x", 8)], "(bvadd x #x01)", "(bvor x m)",
        precond_smt2="(= (bvand x #x01) #x00)",
        param_constraints_smt2="(distinct m #x00)",
    )
    assert result["status"] == "sat" and result["params"]["m"] == "0x01"
```

- Use unique names in `[name, width]` pairs or `{"name":"x","width":8}` objects. Width zero denotes Bool. Supply shared `define-fun` forms in `helpers_smt2`.
- With a sketch, the two terms must agree. Omit the sketch to require a Boolean `spec_smt2` directly. An empty input domain makes the implication trivially true.
- `seed_inputs` accepts complete assignments such as `[{"x":0},{"x":254}]`. Without seeds the engine tries edge patterns. Optional controls include `max_rounds` (64), `timeout_ms` (15000) and `max_threads`.
- `sat` includes verified `params`. `unsat` means even the sampled constraints are inconsistent. A round limit, timeout or unsupported theory gives `unknown`. Inspect `rounds`, `cex_count` (including accepted seeds), `elapsed_ms` and optional `reason`.

### Synthesis benchmarks

Median server time over five release runs per case, excluding transport and independent checks. Z3 4.16.0 and Bitwuzla 0.11.1 both found no violating input after substitution for every returned assignment. For the impossible affine map both found the constraints for inputs 0 through 3 already inconsistent. These checks run separately from the Rust service.

| Template and target | Result | Rounds | ms |
|---|---|---:|---:|
| VPTERNLOGD majority | 0xe8 | 2 | 0.109 |
| VPTERNLOGD select | 0xca | 2 | 0.083 |
| GFNI bit reversal XOR 0x5a | SAT | 6 | 2.164 |
| GFNI CRC-8 (0x07) | SAT | 6 | 2.266 |
| GFNI extended Hamming (8,4) | SAT | 3 | 1.312 |
| GFNI x AND (x >> 1) | UNSAT | 4 | 1.232 |
| VPSHUFB hex digits | SAT | 21 | 2.555 |
| VPSHUFB JSON whitespace | SAT | 7 | 0.737 |
| VPSHUFB HTTP tchar | SAT | 60 | 12.349 |
| Carry-less multiply, low 64 bits | 0x25 | 1 | 1.570 |
| Unsigned 16-bit division by 10, shift 19 | 52429 | 3 | 7.008 |
| Even-byte OR mask | 0x01 | 1 | 0.068 |

The division case used seeds 10, 65535, 9 and 65530. The charset predicates classify all 256 byte values. GFNI results use logical bit rows with row zero in the low byte, so check byte order when encoding a hardware operand.

## Track E • Guards and inductive invariants

### Entry guards

Use `abduce_guard` for a condition that admits at least one entry state while excluding every bad one. The Rust function `abduce_interval_guard` retains its original signature. The new `abduce_guard` accepts an extra `Option<&str>` before the timeout.

```json
{"cmd":"abduce_guard","smt2":"(declare-const idx (_ BitVec 8))(declare-const len (_ BitVec 8))","bad":"(bvuge idx len)","var":"idx","var2":"len","mode":"rel_ult"}
```

| Mode | Guard family | Meaning of bound |
|---|---|---|
| `ule`, `uge` | x ≤ b, x ≥ b | Largest upper or smallest lower bound |
| `nonzero` | x ≠ 0 | 1 |
| `rel_ult`, `rel_ule` | x + k < y, x + k ≤ y | Smallest gap k |
| `no_uadd_ovf` | x + y ≤ MAX − k | Smallest extra headroom k |

All comparisons are unsigned. Both additions must fit the operand width. Use 1–64 bits and matching widths for `var` and `var2`. The last two rows require `var2`.

The guard search keeps base assertions separate from temporary obligations. A successful result requires SAT for base ∧ guard and UNSAT for base ∧ guard ∧ bad. An infeasible guard rules out all stronger choices while leaving weaker ones eligible.

- `always` returns true when the base is feasible and already safe. `vacuous` means the base is inconsistent.
- `proved` returns the weakest usable guard in this family. `proved_partial` returns a checked guard when the search stopped before establishing optimality.
- `unsatisfiable` means the family contains no usable guard. `unknown` means the solver could not establish a result. Only use `guard_smt2` when `non_vacuous` is true.

### Loop invariants

```json
{"cmd":"abduce_invariant","base_smt2":"(declare-const n (_ BitVec 8))","phi_vars":[["i","ii",8]],"init_smt2":"(= i #x00)","step_smt2":"(= ii (bvadd i #x01))","exit_smt2":"(bvuge i n)","bad_smt2":"(bvugt i n)"}
```

```python
from pare_bv_sat import PareBvSatClient

with PareBvSatClient() as client:
    base = "(declare-const idx (_ BitVec 8))(declare-const len (_ BitVec 8))"
    guard = client.abduce_guard(base, "(bvuge idx len)", "idx", var2="len", mode="rel_ult")
    result = client.abduce_invariant(
        "(declare-const n (_ BitVec 8))",
        phi_vars=[("i", "ii", 8)], init_smt2="(= i #x00)",
        step_smt2="(= ii (bvadd i #x01))", exit_smt2="(bvuge i n)",
        bad_smt2="(bvugt i n)", candidate_preds=["(bvule i n)"],
    )
    assert result["status"] == "proved"
    print(result["invariant_smt2"])  # (bvule i n)
```

List every changing variable in `phi_vars` as a triple or as `{"name":"i","next_name":"ii","width":8}`. Missing state declarations are supplied automatically. Use distinct names and widths from 1 to 4096. Other declarations represent shared constants. Keep base assertions independent of changing state and pass state explicitly to helper functions. Supply state constraints in `init_smt2` or `step_smt2`. These fields accept Boolean terms or assertions. Omit `exit_smt2` when the transition already includes the loop condition.

Houdini starts with the optional `candidate_preds` and automatically tests nonzero, signed nonnegativity, unsigned pairwise comparisons, addition overflow and comparisons with shared limits. Single counters up to 64 bits also get interval candidates from the guard search. Each custom predicate is one Boolean term over current variables and shared constants. The solver binds state symbols to their next values simultaneously, respecting nested let scopes. It removes predicates contradicted at entry or by a transition and repeats until the conjunction is inductive.

For `proved`, all four obligations must hold under the shared base.

| Query | Required |
|---|---|
| init | SAT |
| init ∧ ¬I | UNSAT |
| I ∧ ¬exit ∧ step ∧ ¬I′ | UNSAT |
| I ∧ bad | UNSAT |

Safety includes exit states. This proves partial correctness and makes no termination claim. `vacuous` indicates no initial state. `failed` means the surviving conjunction was insufficient and leaves reachability unresolved. `unknown` includes timeouts and unsupported theory. The response reports `non_vacuous` for entry feasibility, `predicates`, `rounds`, `sat_queries`, `elapsed_ms`, optional `reason`, and `invariant_smt2` only for a proof. Both APIs default to a 5000 ms budget. Zero disables the deadline.

### Guard and loop benchmarks

Median server times over five release runs. Z3 4.16.0 and Bitwuzla 0.11.1 independently confirmed both guard queries and all four loop obligations for every successful benchmark result. An additional 144 generated three-bit guard cases matched exhaustive enumeration of all operand pairs and bounds, including 46 successes and 98 cases with no feasible sound guard.

| Case | Result | SAT queries | ms |
|---|---|---:|---:|
| 64-bit pointer and length | len ≤ 0xffff800000000fff | 114 | 11.226 |
| Strict slice index | idx < len | 4 | 0.022 |
| Strict gap of three | idx + 3 < len | 18 | 1.249 |
| 8-bit addition with headroom | sum ≤ 247 | 16 | 0.120 |
| Counter with immutable limit | i ≤ n | 24 | 0.405 |
| Counter with mined bound | i ≤ 42 and signed nonnegative | 27 | 0.140 |
| Two-variable loop | lo ≤ hi and hi ≠ 0 | 14 | 0.376 |
| Counter with no exit and bad above 42 | failed | 29 | 0.517 |
| Contradictory initialization | vacuous | 1 | 0.281 |

## Native `EVIS-CERT-v1` LRAT Certification & Binary Framing

All `EVBD` queries (`solve_bindag`, Mode A `B ...`, Mode B `--sock-fd`) and discovery RPCs (`abduce_guard`, `abduce_invariant`, `cegis_synth`) support opt-in **`EVIS-CERT-v1`** binary LRAT proofs (`emit_cert: true`, default `false` with zero overhead when disabled) verified directly by `evis-cert-check` with **`+0` new proof rules**:

- **Pure-RUP Certified Preprocessing, Inprocessing & Parallel Portfolio (`lrat_bve_trim_v1`)**:
  - Bottom-up 256-bit simulation + Pure-RUP Certified FRAIG sweeping (`run_certified_fraig`) + Pure-RUP structural gate congruence closure (`certified_congruence_closure` over `And`/`Xor`/`Ite`).
  - Iterative Tarjan SCC Equivalent Literal Substitution (`els_lrat`), signature-filtered forward subsumption & 2-hint self-subsuming resolution (`subsume_and_strengthen_lrat`), pure-resolution Bounded Variable Elimination (`bve_lrat` with exact SAT model reconstruction), multi-level clause vivification (`vivify_lrat`), 3-tier LBD retention (`lbd <= 2` core, `lbd <= 3` used tier-2) with watch compaction, and periodic level-0 certified inprocessing during CDCL.
  - **Parallel Certified Portfolio (`max_threads > 1` or `0` auto)**: races up to 4 diverse certified CDCL workers on hard queries with an atomic `stop_flag` and returns the first valid `EVIS-CERT-v1` proof (`--threads 1` remains strictly single-threaded/deterministic).
- **Backward COI LRAT Trimming & Optimal `d` Synthesis**:
  - `trim_lrat_stream` walks backward from the first derived empty clause `[]`, drops unreachable derived clauses, densely renumbers surviving IDs (`num_orig + 1 ..= num_orig + K`) for shorter ULEB128 varints, and synthesizes batched post-last-use `d` deletions.
- **Direct Single-Pass Discovery Certification**:
  - `cegis_synth` filters bad candidates via `< 50 µs` 256-pattern simulation and certifies the winning universal verification obligation in a single direct pass (`solve_evbd_certified`).
  - `abduce_invariant` lowers the shared base contract once and clones across all 3 obligations (`init`, `inductive`, `safety`).
- **Zero-Base64 Binary & Linux `memfd` Cert Framing (`binary_cert_framing_v1`)**:
  - Pass `"cert_framing": "binary"` on JSON requests in `--serve-bin` (or `REQ_FLAG_BIN_CERT_REPLY = 0x20` on `B`/`M`/Mode B EVBD requests) to receive `R <json_len> <n_blobs> <blob0_len> ...\n<json><blobs>` directly on `stdout` (`-25%` wire size vs. base64 NDJSON, zero base64 encode/decode).
  - On Linux `--serve-bin --sock-fd <fd>`, pass `"cert_framing": "memfd"` (or `REQ_FLAG_MEMFD_CERT_REPLY = 0x40`) to pack all cert/EVBD blobs into a single `memfd_create` fd sent back over `SCM_RIGHTS` with a 16-byte `ECRT` header.
  - `PareBvSatClient(..., serve_bin=True)` in `python/pare_bv_sat.py` parses `R ...` binary replies directly into raw `bytes`.

### Certified LRAT Benchmarks (Fat-LTO Release, `--serve-bin` Binary Framing)

| Workload | Baseline (`3c4813f`) | Current (`1T`) | Current (`4T` Portfolio) | Net Improvement vs. Baseline |
|---|---:|---:|---:|---:|
| `magic_div16` (`cegis_synth`, `x / 10`) | 1,248 ms / 4,527 KB (6,036 KB wire) | **801.3 ms / 2,802 KB** | 949.8 ms / 2,802 KB | **1.56× faster, −38.1% cert, −53.6% wire** |
| `magic_div16_by3` (`cegis_synth`, `x / 3`) | 1,994 ms / 6,340 KB | 1,056.9 ms / 4,083 KB | **934.6 ms / 2,683 KB** | **2.13× faster, −57.7% cert** (`4T`) |
| `vpshufb_hex` (`cegis_synth`) | — | **7.88 ms / 1.9 KB** (23 steps) | **8.15 ms / 1.9 KB** | Sub-8 ms certified biclique |
| `abduce_guard_u32` | — | **7.62 ms / 7.7 KB** (311 steps) | — | ~2.6 ms over uncertified |
| `abduce_invariant_u32` (3 obligations) | — | **9.63 ms / 25.2 KB** (629 steps) | — | 6 raw blobs (26.0 KB total) |
| `mul8_distrib` (`a*(b+3) == a*b + 3*a`) | — | **1,046.3 ms / 3,892 KB** (29,887 steps) | 1,182.2 ms / 3,892 KB | −417 KB / −2,649 steps vs. Issue #6 |

### Certified three-operand addition

With `emit_cert: true`, the solver can prove that regrouping three operands preserves their sum, that permuting a full adder preserves its carry, or that a carry-save rewrite preserves the result. For example, it can check `(x + y) + z == x + (y + z)` modulo the word width.

The two additions on each side may produce different individual carries. The prover checks that the **number of carries** entering the next bit agrees. It derives that fact and the equality of the current sum bits from the original gate clauses. A local proof uses at most three data bits and four carry bits. If a column fails, the solver discards the partial proof and falls back to its usual certified path within the remaining deadline. The checker and wire format are unchanged.

These local measurements compare against `3e6b650`. Each time is the median of eight alternating, single-threaded release runs pinned to one CPU core. Times cover the full `cegis_synth` request over `--serve-bin`, excluding independent verification. Sizes are median certificate bytes. The test cases use three independent input words and the identities in `certified_three_operand_adders_and_carry_save`.

| Identity | Width | Previous time | New time | Previous bytes | New bytes |
|---|---:|---:|---:|---:|---:|
| Reordered addition | 32 | 98.65 ms | 4.29 ms | 228,303 | 92,558 |
| Reordered addition | 64 | 198.08 ms | 8.98 ms | 544,222 | 194,151 |
| Reordered addition | 128 | 518.35 ms | 14.44 ms | 1,370,355 | 408,310 |
| Carry-save rewrite | 64 | 15.95 ms | 4.04 ms | 91,824 | 116,073 |
| Full-adder carry permutation | 64 | 5.05 ms | 0.75 ms | 11,244 | 10,271 |

Carry-save proofs can be larger even when generation is faster. The three-input matcher skips the two-input distributive multiplication and single-input division benchmarks.

### Certified multiplication with a constant offset

For two-input checks of `a*(b+k) == a*b + a*m` at widths 7 through 10, the certified solver can reuse a single incremental session across cases. It fixes the common multiplicand and the low bits of the other input, leaving four high bits free. This uses at most 16 assumption bits, even when more worker threads are available. The pattern only selects the search order. A counterexample or timeout stops the search. A global proof requires a final solve without assumptions and uses the same EVIS-CERT-v1 rules.

The following local measurements use `cegis_synth` to find `k` for `m = 3` over `--serve-bin` with one thread pinned to one core. Times include binary transfer and exclude independent replay. Each time is the median of three release runs except the previous 10-bit result. That build timed out at 10 seconds, so the table uses one completed diagnostic run with a 35-second limit. All three new 10-bit runs finished within 3.85 seconds.

| Width | Time at `061ca8c` | New time | Previous bytes | New bytes |
|---|---:|---:|---:|---:|
| 8 | 867 ms | 273 ms | 3,986,150 | 1,635,032 |
| 9 | 3,263 ms | 796 ms | 15,302,394 | 5,205,957 |
| 10 | 15,078 ms | 3,095 ms | 47,336,743 | 17,627,701 |

## License

Apache-2.0
