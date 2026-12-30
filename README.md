# Carve

**A formally verified, standalone ISO C (C89–C23) & ISO C++ (C++98–C++26) compiler written in 100% Pure Taut + Kova — zero C/C++ compiler code, zero LLVM.**

[![CI](https://github.com/taut-lang/carve/actions/workflows/ci.yml/badge.svg)](https://github.com/taut-lang/carve/actions/workflows/ci.yml)
[![Pre-1.0](https://img.shields.io/badge/status-pre--1.0%20(v0.1.0)-f59e0b)](taut.toml)
[![Lean 4](https://img.shields.io/badge/Lean%204.36-2%2C253%20Theorems%20%C2%B7%200%20sorry-10b981)](proofs/lean4/CarveMetatheory.lean)
[![Proof Coverage](https://img.shields.io/badge/Proof%20Coverage-3%2C294%2F3%2C294%20%C2%B7%2025%2F25%20LOCKED__100-0ea5e9)](verify/proof_coverage_allowlist.txt)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

Carve (`carve` & `carve++`) compiles ISO C89–C23, ISO C++98–C++26, and unmodified upstream C/C++ libraries (`sqlite3.c`, `zlib`, `lz4`, `cJSON`, and all **109 / 109** LLVM 23.1.7 `libc++` headers) directly to native Mach-O / ELF64 / PE-COFF executables via [Kova](https://github.com/taut-lang/kova) — with built-in pre-optimization SMT verification (`--verify-c`) and **100.00%** full-repo proof coverage.

---

## Why Carve?

- **100% Pure Taut + Zero LLVM**: Every compiler stage — 8-phase preprocessor, SWAR64 lexer, C/C++ parser, Sema, Itanium `_Z` ABI, SSA IR + aggregate SROA optimizer, Kova codegen, and every test/benchmark harness — is Pure Taut with **0 `.c`/`.cpp`/`.py` compiler source files** and **0 LLVM dependencies**.
- **Strict Standard Isolation & Real Upstream Libraries**: Single immutable `LangOptions` enforces `-std=c89..c2y` and `-std=c++98..c++26` (`-pedantic-errors`, `-fwrapv`, `-fno-exceptions`, `-fcontracts`, `-freflection`). Compiles unmodified `sqlite3.c` (`140,456 LOC`), `zlib v1.3.1`, `lz4 v1.10.0`, `cJSON`, and **`109/109` (`100%`)** unmodified LLVM 23.1.7 `libc++` headers under both C++20 & C++23 (`16/16` runtime parity suites bit-exact vs `clang++ -O2`).
- **Pre-Optimization Formal Verification (`carve --verify-c`)**: Encodes pure-C functions and C++26 P2900 `pre`/`post`/`contract_assert` contracts directly from typed AST/Sema into exact `QF_BV` SMT-LIB **before** optimization can erase undefined behavior — catching `a + 1 > a` signed-overflow UB under ISO C while accurately modeling `-fwrapv` with runnable counterexamples.
- **Fast, Low-RSS, Multi-TU Parallel Compilation (`-j <N>`)**: Formally proved `libc++` aggregate wrapper SROA collapses `bench_mdspan_2d3d.cpp` (`53 -> 3` IR funcs) to beat both Apple Clang 21 and Clang 22.1.8 on runtime (`15.98 ms` vs `22.27 ms` / `27.52 ms`), while deterministic `-j 4` parallel compilation builds 4-TU C++23 `libc++` projects **`2.91×–6.05×` faster** than Apple Clang 21 & Clang 22.1.8.
- **Full-Repo 100.00% Formal Certification**: **`3,294 / 3,294`** safe functions locked (`25/25 LOCKED_100`, `ffi_max=0`, `0 ALLOWLIST`), **`2,253`** `0-sorry` Lean 4.36.0 theorems exported directly from live `spec/` + metatheory, **`25`** `@verify.model_check` protocol models, and **`468 / 468`** SHA-256 token-hash pins.

---

## 30-Second Quickstart

**Prerequisites**: [Taut](https://github.com/taut-lang/taut) (`>= 0.6.1`), [Kova](https://github.com/taut-lang/kova) (`kova`, `libkova`), `z3` (for `--verify-c` & Tier-1/2), and optionally Lean 4 (`v4.36.0`).

```bash
# 1. Build standalone `carve` & `carve++` native compiler binaries (zero LLVM)
taut build cmd/carve/main.taut --backend kova --opt O2 -o carve
ln -sf carve carve++
./carve --version

# 2. Compile & run ISO C89, C23, and C++20/C++23 natively (bit-exact vs Clang)
mkdir -p build/out
./carve   -std=c89 -pedantic-errors -O2 tests/c_conformance/01_c89_core.c -o build/out/c89 && ./build/out/c89
./carve   -std=c23 -O2 tests/c_conformance/05_c23_features.c -o build/out/c23 && ./build/out/c23
./carve++ -std=c++20 -O2 tests/cxx_realworld/rw05_cxx20_concepts_ranges_parser.cpp -o build/out/rw05 && ./build/out/rw05

# 3. Pre-optimization UB & contract verification (catches `a + 1 > a` UB before opt)
./carve --verify-c -std=c17 --fn pick tests/verify_c/pick.c
./carve --verify-c -std=c17 -fwrapv --fn pick --contract "result <= a && result <= b" tests/verify_c/pick.c

# 4. Run core verification & test suites (live=0 zero Perceus leaks)
taut test tests/unit_test.taut --backend kova
taut modelcheck proofs/protocols.taut
taut run tools/verify_lean4/main.taut --backend kova
```

### Pre-Optimization UB & Contract Catch (`carve --verify-c`)

Optimizing C compilers routinely fold `a + 1 > a` to `1` before downstream analyzers inspect the IR. Carve lowers directly from its pre-optimization typed AST/Sema into exact `QF_BV` SMT-LIB (`z3`), preserving `-std=` signed-overflow UB vs `-fwrapv` wraparound:

```c
// tests/verify_c/pick.c
int pick(int a, int b) { return a + 1 > a ? (a <= b ? a : b) : a; }
```

```text
$ ./carve --verify-c -std=c17 --fn pick tests/verify_c/pick.c
  REFUTED pick (ub_signed_overflow): signed 32-bit overflow in `+` [witness: a=2147483647, b=0]

$ ./carve --verify-c -std=c17 -fwrapv --fn pick --contract "result <= a && result <= b" tests/verify_c/pick.c
  REFUTED pick (contract_violation): [witness: a=2147483647, b=-2147483393 -> result=2147483647]
```

### Target Platforms & Standards

| Target | Data Model / ABI | Object Format | CI Runner |
|---|---|---|---|
| `darwin-arm64` | LP64 / AAPCS64 | Mach-O (zero `cc`/`ld`) | `macos-15` |
| `linux-x86_64` · `linux-arm64` | LP64 / SysV & AAPCS64 | ELF64 (+ 2,253 Lean 4 CI) | `ubuntu-24.04` / `-arm` |
| `windows-x86_64` | LLP64 (`sizeof(long)==4`) / Win64 | PE-COFF | `windows-2025` |
| Cross `-c --target=...` | LP64 / LLP64 / ILP32 | `darwin-*`, `linux-{amd64,arm64,riscv64}`, `windows-{amd64,arm64}`, `wasm32`, `arm32` | Verified |

---

## Verified Performance & Footprint Scorecard

Measured on **Apple M4 Max (`arm64-apple-darwin`, `-O3`)** back-to-back against **Apple Clang 21.0.0** and **Homebrew Clang 22.1.8** via `/usr/bin/time -l` (median of 3 compiles, median of 5–7 runs, **100% bit-exact / SHA-256 output parity** + `-O0 == -O3` `--diff-opt` verified). Full per-phase `--time` & PMU tables live in **[`docs/BENCHMARKS.md`](docs/BENCHMARKS.md)**.

| Workload (`-O3`) | Mode | Carve Compile Wall (RSS) | Clang 21 Compile Wall (RSS) | Carve Runtime | Clang 21 / 22.1.8 Runtime | Stripped Binary |
|---|---|---:|---:|---:|---:|---:|
| `sieve.c` (C23 primes `<= 10^6`) | Single-TU | **14.5 ms** (**6.8 MiB**) | 83.9 ms (39.7 MiB) | **8.36 ms** | 12.21 / 11.47 ms | 36.4 KiB |
| `rw01_deflate` (C17 LZ77+Huffman) | Single-TU | **69.1 ms** (**8.8 MiB**) | 162.1 ms (44.4 MiB) | **9.33 ms** | 13.12 / 10.28 ms | 36.4 KiB |
| `bench_mdspan_2d3d.cpp` (C++23 `libc++`) | Warm PCH | **112.9 ms** (**38.9 MiB**) | 236.3 ms (58.1 MiB) | **15.98 ms** | 22.27 / 27.52 ms | 36.4 KiB |
| `related_post_gen` (5k, C++23 `libc++`) | Warm PCH | 1,042 ms (123.5 MiB) | **930 ms** (98.0 MiB) | **8.64 ms** | 12.53 / 14.64 ms | 67.1 KiB |
| `related_post_gen` (20k, C++23 `libc++`) | Warm PCH | — | — | **115.09 ms** | 158.70 / 241.27 ms | 67.1 KiB |
| 4-TU Shared-Preamble C++23 `libc++` | `-j 4` Parallel | **533.0 ms** (117.1 MiB) | 1,553.5 ms (87.0 MiB) | Bit-exact | **2.91× / 5.06×** faster build | — |
| 4-TU Heavy Independent C++23 `libc++` | `-j 4` Parallel | **708.2 ms** (119.5 MiB) | 3,347.6 ms (96.3 MiB) | Bit-exact | **4.73× / 6.05×** faster build | — |

### Conformance Highlights (`docs/CONFORMANCE.md`)
- **ISO C**: **`220 / 220` (`100%`)** official `c-testsuite`, **`312 / 312`** `c-torture` (`0 XFAIL`), **`60 / 60`** differential C fuzzer, unmodified `sqlite3.c` (`140,456 LOC`), `zlib v1.3.1`, `lz4 v1.10.0`, `cJSON`.
- **ISO C++**: **`288 / 288`** `g++.dg`-style C++98–C++26 (`0 XFAIL`), **`281 / 281`** native E2E, **`32 / 32`** standards parity, **`9 / 9`** bidirectional Clang/Carve ABI oracle, **`109 / 109` (`100%`)** unmodified LLVM 23.1.7 `libc++` headers under C++20 & C++23 + `16 / 16` runtime parity suites ([`tests/conformance/libcxx_status.md`](tests/conformance/libcxx_status.md)).

> **Honest Pre-1.0 Gaps**: Carve is pre-1.0 (`v0.1.0`). Windows x86_64 C++ EH currently uses TU-local `-O2`-sound `SYM_RETURNS_TWICE` SJLJ until upstream Kova adds native SEH `.pdata` `UNW_FLAG_EHANDLER` / cross-DLL EH; cold single-TU heavy `libc++` parsing (`related_post_gen` cold CPU `1,410 ms` vs Apple Clang 21 `650 ms`), upstream `libstdc++` self-compilation, `<iostream>`/locale/`<regex>` `libc++` dylib coverage, and SLP/stencil NEON/AVX2 auto-vectorization + ThinLTO/PGO remain open on [`docs/ROADMAP.md`](docs/ROADMAP.md).

---

## Formal Verification Architecture

Carve proves its production kernels (`spec/`) directly — exporting theorems straight into Lean 4 with zero detached proof mirrors and strict `D-53` layer separation:

```mermaid
flowchart LR
    SRC["C89-C23 / C++98-C++26"] --> PP["preproc/ + front/ (SWAR64 + 8-Phase PP)"]
    PP --> SEMA["sema/ + layout/ + abi/ (Itanium ABI + 61 Nominal Types)"]
    SEMA --> VC["verify_c/ (Pre-Opt QF_BV SMT + P2900 Contracts)"]
    SEMA --> IR["ir/ (SSA IR + Proved libc++ SROA + opt_kir)"]
    IR --> KOVA["backend/kova/ (Native Mach-O / ELF64 / PE-COFF)"]

    SPEC["spec/ (Live Production Verified Kernels)"] --> SEMA
    SPEC --> IR

    T1["Tier 1: Taut L0/L1-Z3 (3,294/3,294 = 100.00% Safe)"] -.-> IR
    T2["Tier 2: ModelCheck (25 Compiler & EH Protocol Models)"] -.-> SEMA
    T3["Tier 3: Lean 4.36.0 (2,253 Theorems, 0 sorry)"] -.-> SPEC
    PINS["Source Pins (468/468 SHA-256 Token Hashes)"] -.-> T3
```

| Verification Layer (`D-53`) | Engine / Gate | Verified Coverage | Audit Standard |
|---|---|---|---|
| **Tier 1 · Static Proof Coverage** | `taut check` + `tools/check_proof_coverage` | **`3,294 / 3,294` (`100.00%`)** safe functions · **`25 / 25 LOCKED_100`** (`ffi_max=0`) · **`0 ALLOWLIST`** | Unified `D-08` overflow/narrowing checks, `0` `W0466`, `61` nominal `type` handles, `31` `@ffi.repr(UInt8)` tag enums |
| **Tier 2 · Protocol Model Checking** | `taut modelcheck proofs/protocols*.taut` | **`25` models PASS** (safety proofs + fault-injected negative controls) | Preproc hide-set, `#pragma pack`, tentative/weak linkage, C11 `_Atomic`, RAII LIFO unwind, `__cxa_guard`, `inplace_vector`, & Win64 SJLJ EH |
| **Tier 3 · Direct-Production Lean 4** | `tools/verify_lean4` (`Lean v4.36.0` + `lake build`) | **`2,253` audited theorems · `0 sorry`** (`1,283+` direct-exported from `spec/` + `970` metatheory) | Standard axioms `[propext, Classical.choice, Quot.sound]` only; `0` drift against `TautSpecDefs.lean` |
| **Source-to-Proof Pinning** | `tools/check_pins --self-test` ([`verify/pins.txt`](verify/pins.txt)) | **`468 / 468` PASS** (canonical lexer-token SHA-256 hashes) | Tamper `--self-test` rejects 1-token source drift fail-closed |
| **Unit & Cross-Platform CI** | `taut test` + 4-OS GitHub Actions | **`74 / 74`** unit tests (`live=0`), **`281 / 281`** E2E, `darwin-arm64` / `linux-x86_64` / `linux-arm64` / `windows-x86_64` | Bit-exact `-O0 == -O3` (`--diff-opt`) + `0` `lint_style`/`lint_oop`/`arch_dag` violations |

---

## Documentation & Ecosystem

### Project Docs
- **[Benchmarks (`docs/BENCHMARKS.md`)](docs/BENCHMARKS.md)** — Full Apple M4 Max `-O3` head-to-head vs Apple Clang 21 & Clang 22.1.8, PMU counts, and `-j 4` scaling.
- **[Standards Conformance (`docs/CONFORMANCE.md`)](docs/CONFORMANCE.md)** — ISO C89–C23 & C++98–C++26 proposal coverage, built-in headers, and scope boundaries.
- **[Upstream `libc++` Status (`tests/conformance/libcxx_status.md`)](tests/conformance/libcxx_status.md)** — 109/109 header matrix & 16 native runtime parity suites.
- **[Roadmap (`docs/ROADMAP.md`)](docs/ROADMAP.md)** — Remaining Win64 native SEH, `libstdc++`, and vectorization milestones.

### Taut Ecosystem
- **[`taut-lang/taut`](https://github.com/taut-lang/taut)** — Pure-Taut formally verified systems language & self-hosting compiler.
- **[`taut-lang/kova`](https://github.com/taut-lang/kova)** — Zero-LLVM verified native backend (`Mach-O`, `ELF64`, `PE-COFF`).
- **[`taut-lang/taut-kit`](https://github.com/taut-lang/taut-kit)** — Shared zero-dep Pure-Taut compiler, coroutine, and verification foundation libraries.
- **[Live Taut Arena Dashboard](https://taut-lang.github.io/taut-arena/)** · **[Live Taut Leaderboards](https://taut-lang.github.io/taut-leaderboards/)** — Continuous cross-ecosystem verification and benchmark scoreboards.

---

## Contributing & License

Contributions are welcome — run `taut fmt --check`, `tools/check_proof_coverage`, `tools/check_pins --self-test`, `tools/verify_lean4`, and `taut test tests/unit_test.taut --backend kova` before opening a PR.
All changes must preserve `25/25 LOCKED_100` (`0 ALLOWLIST`) and `0 sorry` Lean 4 proof invariants.
Licensed under the **Apache License 2.0** — see [LICENSE](LICENSE).
