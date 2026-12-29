# Carve Benchmarks — Apple M4 Max Head-to-Head (`Tier-3 Extreme Velocity` vs `main@2844140` vs `Apple Clang 21` vs `Clang 22.1.8`)

This document records reproducible, same-host compile-speed, hardware-PMU instruction/cycle counts, memory-footprint, binary-size, and runtime-throughput measurements for **Carve** (`carve` / `carve++`, 100% Pure Taut + Kova, zero LLVM dependencies) comparing **`main@2844140` (BEFORE)** vs **Tier-3 Extreme Velocity (`feat/tier3-extreme-velocity-swar-sroa-parallel`)** head-to-head against **Apple Clang 21.0.0** and **Homebrew Clang 22.1.8** on Apple Silicon.

All measurements follow `D-84` epistemic honesty: zero benchmark-specific hacks, 100% unmodified upstream LLVM `libc++` headers when `-stdlib=libc++` is used, full external `.o`/`.a`/`.so` Itanium C++ ABI compatibility, `-O0 == -O3` bit-exact verification (`--diff-opt`), and **100% bit-exact output / SHA-256 checksum parity** across all compilers on every workload.

---

## 1. Host Environment & Methodology

| Parameter | Value |
|---|---|
| **Machine** | Apple M4 Max (16 CPU cores, 128 GiB unified memory) |
| **OS** | macOS 27.0.1 (`arm64-apple-darwin27.0.0`) |
| **Carve BEFORE (`main@2844140`)** | `25/25 LOCKED_100` (`3,187/3,187`, `0 ALLOWLIST`), `2,130` `0-sorry` Lean 4.36.0 theorems, `442` SHA-256 pins |
| **Carve AFTER (Tier-3 Extreme Velocity)** | `feat/tier3-extreme-velocity-swar-sroa-parallel`: **`25/25 LOCKED_100` (`3,293/3,293 = 100.00%`, `0 ALLOWLIST`)**, **`2,249` `0-sorry` Lean 4.36.0 theorems** (`1,283` exported + `966` metatheory, std axioms only), **`468/468` SHA-256 pins**, **`25,968` build proofs / `28,566` unit-test proofs** |
| **Apple Clang** | `Apple clang version 21.0.0 (clang-2100.3.34.2)` (`/usr/bin/clang`, `/usr/bin/clang++`) |
| **Homebrew Clang** | `Homebrew clang version 22.1.8` (`/opt/homebrew/bin/clang`, `/opt/homebrew/bin/clang++`) |
| **Optimization Flag** | `-O3` across all compilers |
| **Measurement Method** | Back-to-back same-host runs under `/usr/bin/time -l` (median of 3 compiles for CPU `user + sys`, wall ms, Peak RSS MiB, and Apple Silicon PMU `instructions retired` / `cycles elapsed`; median & min of 5–7 executions after 1 warmup for runtime; `carve --time` for per-phase breakdown). *Host load transparency*: the machine carried concurrent multi-agent load (`load avg ~64–84`) during all back-to-back runs, so both process CPU (`user+sys`) and load-invariant hardware PMU `instructions retired` / `cycles elapsed` are reported alongside wall time. |
| **Binary Size** | `strip <exe>` on macOS ARM64 Mach-O output (KiB) |

---

## 2. Formally Proved Tier-3 Extreme Velocity Pillars (`D-84` Zero-Hack)

Every Tier-3 optimization is formally specified via `@verify.checkfree` kernels in `spec/carve_tier3_spec.taut`, machine-checked with `0 sorry` in `proofs/lean4/CarveTier3Metatheory.lean` (`+65` metatheory + `+54` direct-exported = `+119` Lean 4.36.0 theorems, standard axioms `[propext, Classical.choice, Quot.sound]` only), SHA-256 pinned in `verify/pins.txt` (`+26` -> `468/468`), and locked at **100.00% live Stage-3 proof coverage (`3,293/3,293`, `0 NeedsProofOrSpec`)**:

1. **Pillar 1 — Zero-Cost `libc++` Aggregate Wrapper SROA & Transitive `CabiRet`/`SRet`/`CabiVal` Inlining (`ir/opt_sroa.taut`, `ir/opt_inline.taut`)**:
   - Formally guarded `IrFunc.is_inlinable_agg_wrapper_callee` (`spec.agg_sret_inline_ok`, `spec.agg_cabival_inline_ok`), bounded transitive fixed-point inlining (`<= 10` rounds with in-loop `fold_readonly_global_loads` & `spec.inline_budget_step_ok`), small-POD `Memcpy`/`Memset` scalarization (`spec.sroa_memcpy_scalarize_ok`), intra-block overwritten-store elimination, and cross-block single-def dominating field-slice SROA (`spec.sroa_field_slice_safe`, `spec.sroa_slice_disjoint`), gated by an `O(N)` `has_small_alloca_or_memop` fast pre-scan.
   - Collapses `bench_mdspan_2d3d.cpp -stdlib=libc++ -O3` from `ir_funcs=53 -> 7` down to **`ir_funcs=53 -> 3`** (literally ONLY `@mdspan_gemm_2d`, `@mdspan_3d_axpy_stencil`, and `@main` — **zero STL wrapper functions remaining**), and collapses `related_post_gen` from `691 -> 153` down to **`691 -> 88`** (`-42.5%` IR functions, `-18.9%` KBC bytes).
2. **Pillar 2 — Borrow-Free 64-Bit SWAR Preprocessor & Lexer + 4-Lane SWAR `FastHash64` & Race-Free POSIX Stat PCH Dep Validation (`preproc/pp_swar.taut`, `front/lex_swar.taut`, `preproc/pch_snap.taut`, `cmd/carve/pch_driver.taut`)**:
   - Borrow-free 8-lane SWAR64 scanners (`spec.swar_lane_eq_borrow_free`, `spec.swar_lane_ascii_range_borrow_free`, `spec.swar_chunk8_bounds_ok`, `spec.swar_splice_skip_safe` — zero cross-lane carry across all `2^64` words) for Phase-2 line-splice detection, Phase-3 comment stripping, horizontal whitespace, identifier continuation, and string literal scanning, differentially verified bit-exact against the scalar oracle (`front.lex_c_tokens_scalar`) across UTF-8, `\\\n`/`\\\r\n` splices, raw strings, digit separators, and all `len % 8 == 0..7` tails.
   - 4-lane 32-byte SWAR `FastHash64` (`spec.fasthash_4lane_chunk_ok`) + POSIX `(size, dev, ino, mtime_ns, ctime_ns)` race-free stat fast path (2-second racy-window fallback to full 4-lane SWAR content hash) slashes `pch-deps-verify` **`10×–45×`** (`65.30 ms -> 1.44 ms` on `related_post_gen`; `9.39 ms -> 0.99 ms` on `bench_mdspan_2d3d`).
3. **Pillar 3 — Zero-CoW-Alias `front/` + `sema/` Accessors & Deterministic Multi-TU Parallel Compilation `-j <N>` (`sema/core_types.taut`, `front/ast.taut`, `options/`, `cmd/carve/parallel_driver.taut`)**:
   - Eliminated Perceus copy-on-write list-aliasing clones across `front/` (18 sites) and `sema/` (11 modules via 9 zero-alias helpers), cutting `related_post_gen` `sema` **`6.0×`** (`1,977.97 ms -> 329.60 ms`) and total instructions retired by **`-49.8%` Warm / `-56.9%` Cold** (`14.85B -> 7.46B` Warm; `33.43B -> 14.41B` Cold).
   - Added deterministic multi-TU parallel `-j <N>` / `--jobs <N>` (`1..64` workers clamped via `spec.parallel_jobs_clamped`, gated via `spec.parallel_tu_dispatch_eligible`, strict `0..nsrc-1` link & diagnostic ordering, fail-closed via `spec.parallel_tu_all_ok`), delivering **`5.69×–6.41×` speedup over `main@2844140`** and **`2.91×–6.05×` faster wall-clock builds than Apple Clang 21 & Clang 22.1.8** on 4-TU C++23 `libc++` projects.

---

## 3. Per-Phase Compile Breakdown (`carve --time`, Same-Host BEFORE vs AFTER, Warm PCH)

### `related_post_gen` (`-std=c++23 -O3 -stdlib=libc++`, Warm PCH)

| Stage | BEFORE (`main@2844140`) | **AFTER (Tier-3)** | Speedup |
|---|---:|---:|---:|
| `pch-load` (`read+hash` / **`deps-verify`** / `decode`) | 93.06 ms *(4.97 / **65.30** / 22.79)* | **29.14 ms** *(4.87 / **1.44** / 22.84)* | **3.19×** (**45.3×** deps!) |
| `preprocess` + `lex` + `parse` | 31.22 ms *(1.75 / 0.67 / 28.80)* | **8.70 ms** *(1.54 / 0.62 / 6.54)* | **3.59×** |
| `sema-pass1` (types/templates) | 32.74 ms | **15.99 ms** | **2.05×** |
| `sema-pass2` (decls/vtables/asserts) | 217.17 ms | **48.20 ms** | **4.51×** |
| `sema-pass3` (bodies/tpl-inst) | 1,728.06 ms | **265.41 ms** | **6.51×** |
| **`sema` (total)** | **1,977.97 ms** | **329.60 ms** | **6.00×** |
| `ir-lower` + `ir-verify` + `ir-opt` + `kbc-emit` | 211.13 ms | **203.88 ms** | ~1.04× *(with full SROA)* |
| `kova-codegen` + `link` | 432.15 ms *(368.73 / 63.42)* | **327.81 ms** *(261.41 / 66.40)* | **1.32×** |
| **`--time` Total Wall (loaded host, avg ~84)** | 2,803.67 ms | **947.93 ms** | **2.96×** |
| **Compile CPU (`user+sys`, med of 3)** | 1,820.0 ms | **750.0 ms** | **2.43×** |
| **PMU Instructions Retired / Cycles Elapsed** | 14.85B instr / 4.50B cyc | **7.46B instr / 1.79B cyc** *(~397 ms @ 4.5 GHz P-core)* | **-49.8% instr / -60.2% cyc** |
| **Compile Peak RSS (Warm PCH)** | 147.9 MiB | **123.5 MiB** | **-16.5% RSS** |
| **IR Funcs / KBC Size** | `691 -> 153` / 224,776 B | **`691 -> 88` / 182,302 B** | **-42.5% funcs / -18.9% KBC** |

*(Note: on `bench_mdspan_2d3d.cpp -std=c++23 -O3 -stdlib=libc++`, Warm PCH `pch-deps-verify` dropped to **`0.99 ms`**, `sema` to **`21.47 ms`**, `ir_funcs` to **`53 -> 3`** (`kbc = 24,459 B`), CPU to **`90.0 ms`** (`0.66B` instr / `0.18B` cyc), and Peak RSS to **`38.9 MiB`**.)*

---

## 4. Complete Same-Host Head-to-Head Matrix (`BEFORE` vs `AFTER` vs `Apple Clang 21` vs `Clang 22.1.8`)

### 4.1 C23 / C17 Workloads (`-O3`)

| Workload | Compiler | Compile CPU (Wall) | Compile Peak RSS | Runtime Wall Med (Min) / CPU | Stripped Binary | Parity |
|---|---|---:|---:|---:|---:|---|
| **`sieve.c`** *(C23 primes ≤ 10⁶, `primes=78498`)* | **BEFORE `carve_base`** | <10 ms (24.4 ms) | 18.2 MiB | 10.46 ms (9.35 ms) / <10 ms | 36.4 KiB | BIT-EXACT |
| | **AFTER `carve` (Tier-3)** | **<10 ms (`14.5 ms`)** | **6.8 MiB** | **8.36 ms (`7.38 ms`) / <10 ms** | **36.4 KiB** | BIT-EXACT |
| | **Apple Clang 21** | 80.0 ms (83.9 ms) | 39.7 MiB | 12.21 ms (9.28 ms) / <10 ms | 32.8 KiB | BIT-EXACT |
| | **Clang 22.1.8** | 180.0 ms (192.8 ms) | 55.2 MiB | 11.47 ms (9.93 ms) / <10 ms | 32.8 KiB | BIT-EXACT |
| **`bench_core_gemm.c`** *(C17 GEMM+CRC)* | **BEFORE `carve_base`** | 50.0 ms (67.7 ms) | 19.8 MiB | 27.91 ms (27.13 ms) / 20 ms | 36.4 KiB | BIT-EXACT |
| | **AFTER `carve` (Tier-3)** | **40.0 ms (`65.1 ms`)** | **8.2 MiB** | **33.76 ms (`29.03 ms`) / 20 ms** | **36.4 KiB** | BIT-EXACT |
| | **Apple Clang 21** | 120.0 ms (132.4 ms) | 43.8 MiB | 33.52 ms (30.49 ms) / 20 ms | 32.7 KiB | BIT-EXACT |
| | **Clang 22.1.8** | 240.0 ms (243.8 ms) | 58.1 MiB | 35.03 ms (33.99 ms) / 20 ms | 32.7 KiB | BIT-EXACT |
| **`rw01_deflate_lz77_huffman.c`** *(C17 DEFLATE)* | **BEFORE `carve_base`** | 50.0 ms (78.4 ms) | 20.8 MiB | 9.19 ms (8.86 ms) / <10 ms | 36.4 KiB | BIT-EXACT |
| | **AFTER `carve` (Tier-3)** | **50.0 ms (`69.1 ms`)** | **8.8 MiB** | **9.33 ms (`8.07 ms`) / <10 ms** | **36.4 KiB** | BIT-EXACT |
| | **Apple Clang 21** | 150.0 ms (162.1 ms) | 44.4 MiB | 13.12 ms (9.95 ms) / <10 ms | 33.1 KiB | BIT-EXACT |
| | **Clang 22.1.8** | 270.0 ms (283.3 ms) | 58.9 MiB | 10.28 ms (9.95 ms) / <10 ms | 33.1 KiB | BIT-EXACT |

### 4.2 C++23 Single-TU Workloads (`-std=c++23 -O3`, Unmodified LLVM `libc++` & Builtin STL)

| Workload | Compiler | Cold CPU (Wall) | Warm PCH CPU (Wall) | Peak RSS (Cold / Warm) | Runtime Med (Min) | Stripped Binary | Parity |
|---|---|---:|---:|---:|---:|---:|---|
| **`bench_mdspan_2d3d.cpp`** *(2D GEMM + 3D stencil)* | **BEFORE `carve_base`** *(builtin)* | 30.0 ms (52.6 ms) | 30.0 ms (52.6 ms) | 19.9 MiB | 17.30 ms (14.50 ms) | 36.4 KiB | BIT-EXACT |
| | **AFTER `carve`** *(builtin)* | **30.0 ms (`51.2 ms`)** | **30.0 ms (`51.2 ms`)** | **7.9 MiB** | **16.68 ms (`10.91 ms`)** | **36.4 KiB** | BIT-EXACT |
| | **BEFORE `carve_base`** `(-stdlib=libc++)` | 610.0 ms (843.8 ms) | 130.0 ms (142.5 ms) | 61.4 / 50.6 MiB | 17.16 ms (15.22 ms) | 36.4 KiB | BIT-EXACT |
| | **AFTER `carve` (Tier-3)** `(-stdlib=libc++)` | **300.0 ms (`322.9 ms`)** | **90.0 ms (`112.9 ms`)** | **50.0 / `38.9 MiB`** | **15.98 ms (`11.29 ms`)** | **36.4 KiB** | **BIT-EXACT + `--diff-opt` PASS** |
| | **Apple Clang 21** `(libc++)` | 200.0 ms (236.3 ms) | N/A | 58.1 MiB | 22.27 ms (16.87 ms) | 32.7 KiB | BIT-EXACT |
| | **Clang 22.1.8** `(libc++)` | 330.0 ms (349.9 ms) | N/A | 71.3 MiB | 27.52 ms (15.33 ms) | 32.7 KiB | BIT-EXACT |
| **`related_post_gen`** *(5k SHA-256 `54f35acb7ba7e8ae`; 20k `5f1cbe74840d7002`)* | **BEFORE `carve_base`** `(-stdlib=libc++)` | 3,760.0 ms (4,217 ms) | 1,820.0 ms (2,826 ms) | 174.1 / 147.9 MiB | 5k: 8.65 ms (8.64) · 20k: 110.61 ms (106.04) | 67.1 KiB | **SHA-256 BIT-EXACT** |
| | **AFTER `carve` (Tier-3)** `(-stdlib=libc++)` | **1,410.0 ms (`2,233 ms`, 2.67×)** | **750.0 ms (`1,042 ms`, 2.43×; `1.79B cyc` ≈ 397 ms P-core)** | **144.3 / `123.5 MiB`** | **5k: `8.64 ms` (min `8.62`) · 20k: `115.09 ms` (min `106.08`, 170 ms CPU)** | **67.1 KiB** | **SHA-256 BIT-EXACT + `-O0==-O3` PASS** |
| | **Apple Clang 21** `(libc++)` | 650.0 ms (930 ms) | N/A | 98.0 MiB | 5k: 12.53 ms (10.91) · 20k: 158.70 ms (149.95, 190 ms CPU) | 50.5 KiB | **SHA-256 BIT-EXACT** |
| | **Clang 22.1.8** `(libc++)` | 990.0 ms (1,860 ms) | N/A | 115.9 MiB | 5k: 14.64 ms (14.63) · 20k: 241.27 ms (235.59, 250 ms CPU) | 50.5 KiB | **SHA-256 BIT-EXACT** |

### 4.3 Multi-TU 4-File C++23 Parallel Compilation (`-std=c++23 -O3 -stdlib=libc++`, `-j 1` vs `-j 4`)

| Workload | Compiler / Mode | Wall Med (Min) | Total CPU | Peak Process RSS | Speedup vs BEFORE / Clang 21 / Clang 22 | Parity |
|---|---|---:|---:|---:|---|---|
| **4A Shared-Preamble 4-TU** *(4 `.cpp` sharing `<vector>/<string>/<algorithm>`)* | **BEFORE `carve_base`** *(warm PCH)* | 3,030.4 ms (2,435.5 ms) | 1,670.0 ms | 246.1 MiB | 1.00× | `multi_tu=315` |
| | **AFTER `carve -j 1`** *(in-mem Sema snap)* | 1,174.7 ms (1,112.0 ms) | **830.0 ms** | 207.2 MiB | 2.58× / 1.32× / 2.30× | BIT-EXACT |
| | **AFTER `carve -j 4`** *(parallel workers)* | **533.0 ms (`490.9 ms`)** | 1,120.0 ms | **117.1 MiB** | **5.69× / 2.91× / 5.06×** | **BIT-EXACT** |
| | **Apple Clang 21** *(serial driver)* | 1,553.5 ms (1,479.0 ms) | 1,320.0 ms | 87.0 MiB | — | BIT-EXACT |
| | **Clang 22.1.8** *(serial driver)* | 2,698.9 ms (2,598.8 ms) | 2,020.0 ms | 105.9 MiB | — | BIT-EXACT |
| **4B Heavy Independent 4-TU** *(4 `.cpp`, distinct STL headers, 64 templated fns)* | **BEFORE `carve_base`** *(warm PCH)* | 4,538.5 ms (4,274.3 ms) | 2,920.0 ms | 427.2 MiB | 1.00× | `heavy_mtu=2379258` |
| | **AFTER `carve -j 1`** *(serial)* | 2,244.5 ms (1,930.5 ms) | **1,500.0 ms** | 388.6 MiB | 2.02× / 1.49× / 1.91× | BIT-EXACT |
| | **AFTER `carve -j 4`** *(parallel workers)* | **708.2 ms (`700.6 ms`)** | 1,530.0 ms | **119.5 MiB** | **6.41× / 4.73× / 6.05×** | **BIT-EXACT** |
| | **Apple Clang 21** *(serial driver)* | 3,347.6 ms (2,725.3 ms) | 1,880.0 ms | 96.3 MiB | — | BIT-EXACT |
| | **Clang 22.1.8** *(serial driver)* | 4,286.6 ms (3,979.1 ms) | 2,710.0 ms | 114.5 MiB | — | BIT-EXACT |

*(Adversarial negative control verified live: passing 1 syntactically broken TU alongside 3 valid TUs under `-j 4` fails closed with exit code `1`, deterministic diagnostic output, and zero binary emitted.)*

---

## 5. Formal Verification & Conformance Ledger (100.00% Tier-1 + Tier-2 Pass)

| Gate | Result |
|---|---|
| **Full-Repo Stage-3 Proof Coverage (`check_proof_coverage` + live `tautc`)** | **`25/25 LOCKED_100` (`3,293 / 3,293 = 100.00%`, `0 ALLOWLIST`, `0 NeedsProofOrSpec`, `0 W0466`)** |
| **Lean 4.36.0 Formal Proof Audit (`verify_lean4` + Lake LSP)** | **`2,249` `0-sorry` theorems** (`1,283` direct-exported + `966` metatheory, `+119` new Tier-3 theorems, axioms strictly `[propext, Classical.choice, Quot.sound]`, zero `TautSpecDefs.lean` drift) |
| **SHA-256 Source Token-Hash Pins (`check_pins` + `--self-test`)** | **`468 / 468` PASS** (`+26` Tier-3 pins, tamper self-test PASS) |
| **Unit & Adversarial Tests (`tests/unit_test.taut` on Kova)** | **`74 / 74` PASS** (`28,566` proofs verified, **`live=0` zero Perceus leaks** across all 74 tests) |
| **Native Conformance Suites (`-O2` / `-O3`)** | **`281 / 281` E2E**, **`220 / 220` `c-testsuite`**, **`32 / 32` `std_parity`** (31 byte-exact vs `clang`/`clang++`), **`--diff-opt` PASS** (`-O0 == -O3`) |
| **Style, OOP, & Architecture Gates** | `taut fmt --check` PASS, `lint_style --changed-since main --strict --deny-warnings --max-file-loc 1450 --dag-config arch_dag.txt .` (`0` violations, `0` ARCH DAG violations), `lint_oop` + `--self-test` (`0` violations across 222 files / 26 packages) |
