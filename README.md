# Carve — Formally Verified Standalone ISO C & C++ Compiler

[![CI](https://github.com/taut-lang/carve/actions/workflows/ci.yml/badge.svg)](https://github.com/taut-lang/carve/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Language: 100% Pure Taut](https://img.shields.io/badge/Written%20in-100%25%20Pure%20Taut%20%2B%20Kova-0d9488.svg)](https://github.com/taut-lang/taut)
[![LLVM: Zero](https://img.shields.io/badge/LLVM%20Dependencies-ZERO-16a34a.svg)](#architecture)

**Carve** (`carve` & `carve++`) is a standalone, formally verified **ISO C (C89–C23)** and **ISO C++ (C++98–C++26)** compiler written in **100% Pure Taut + Kova** — with **zero `.c`/`.cpp`/`.py` compiler/tooling source files** and **zero LLVM dependencies**.

---

## Why Carve?

Modern C/C++ toolchains bundle tens of millions of lines of unverified C++ code, fragile flag side-channels, and multi-gigabyte LLVM dependencies. Carve explores a different point in the design space:

- **100% Pure Taut + Kova**: Every phase — CLI flag parsing, 8-phase preprocessor, production verified kernel (`spec/`), target data-model layout & C-ABI classifier, lexer, parser, semantic checker, pre-optimization C verifier (`--verify-c`), SSA IR lowerer, Itanium `_Z` mangler, Kova KIR code generator, and all test/benchmark/audit runners — is written in verified Pure Taut (`<= 1,450` LOC per file, adopting Taut `D-54` nominal `type` handles, `D-76` chained `.as`/`.wrapping_as` & `impl Trait for Type {}`, `@ffi.repr(UInt8)` unit tag enums, zero-heap `c"..."`/`b"..."` `.rodata` literals, `T.type.size`/`align`/`offset_of` ABI headers, `for i, x in xs` L0-bounds-elided iteration, `@embed("include/") EmbedDir` static `.rodata` header assets, `@verify.lean`, and `taut_kit.fmt_lint.OopStyleLinter`) and compiles directly to native Mach-O / ELF64 / PE-COFF via [Kova](https://github.com/taut-lang/kova).
- **Single Immutable `LangOptions` Truth & Strict Standard Isolation**: Every standard (`c89`..`c2y`, `gnu89`..`gnu2y`, `c++98`..`c++26`, `gnu++98`..`gnu++26`) and semantic/dialect switch (`-pedantic-errors`, `-fwrapv`, `-fsanitize=undefined`, `-funsigned-char`, `-fshort-enums`, `-fno-exceptions`, `-fno-rtti`, `-fno-concepts`, `-fno-coroutines`, `-fno-modules`, `-fno-char8_t`, `-fcontracts`/`-fno-contracts`, `-fcontract-semantic=ignore|observe|enforce|quick_enforce`, `-freflection`/`-fno-reflection`, `-ffreestanding`) is parsed once into one immutable record so projects pinned to older standards (`-std=c89`, `-std=c17`, `-std=c++14`, `-std=c++17`, `-std=c++20`, `-std=c++23`) deterministically reject newer syntax.
- **Pre-Optimization C/C++ Verification (`carve --verify-c`)**: Encodes pure-C integer functions and C++26 P2900R14 `pre`/`post`/`contract_assert` contracts directly from Carve's typed AST/Sema into exact `QF_BV` SMT-LIB **before** any optimizer can erase undefined behavior — catching bugs like `a + 1 > a` under ISO C signed-overflow semantics, modeling `-fwrapv` wraparound accurately, proving/refuting C++26 contracts with runnable counterexamples and explicit D-53 trust boundaries, and lowering `[[assume(expr)]]` into Kova KIR `assume %tc`.
- **Direct-Production 3-Tier Formal Verification (`0 sorry`) + Marmot-Style Token-Hash Pinning**: Static SMT bounds/overflow proofs (`taut check`, unified `D-08` overflow & narrowing verification, **10,964+ compiler proofs**), exhaustive protocol model checking with negative fault controls (`taut modelcheck`, **8 protocols / 16 models** incl. Win64 SJLJ EH clear-on-destroy guard safety), **823 machine-checked Lean 4 proofs (`0 sorry`)** — including **648 theorems exported directly from live production `spec/`** (zero detached mirror copies!) + **175 universal metatheory theorems** — and **169 production-to-proof SHA-256 token-hash pins** (`verify/pins.txt`) that fail closed on 1-token source drift.
- **Fast, Low-RSS Native Compilation (Kova Wave 17 Synergy)**: With **Kova Wave 17** (`P6`–`P9`, `P1` multi-ret inlining, `P3` multi-cluster jump tables, `P4` general SROA) + Carve's `ir/opt_kir.taut` (reachability pruning, read-only param promotion, `.nsw`, `final` devirtualization, zero-bitcast `load.ptr<as0>`/`call.ptr<as0>`/`ptr_add.ptr<as0>`), Carve compiles **ALL `8/8` C & C++ workloads `1.53x–5.10x` faster** than Apple Clang 21.0 with **`26%–60%` lower peak RSS (`17.6–76.4 MiB` vs `43.8–115.4 MiB`)**, beats Apple Clang 21.0 runtime on `4/8` workloads at `-O2` (`0.90x–0.97x`) and `3/8` at `-O3` (`rw02_json` `0.98x`, `rw05_cxx20_query` `0.99x`, `rw06_cxx20_json_fmt` `0.93x`, with `rw01`/`rw03`/`rw04`/`bench_gemm` within `1%–5%`) across **16/16 bit-exact comparisons**!
- **Reusable Pure-Taut C/C++ Header Index API (`front.CarveHeaderIndex`, CL-05)**: Exposes Carve's ISO C/C++ parser and verified target layout engine directly to downstream Taut ecosystem compilers and FFI binding tools to extract structs/bitfields, enums, typedefs, and `extern "C"` prototypes with LP64/LLP64/ILP32 layout accuracy.

---

## Architecture

```
  C / C++ Source (.c / .cc / .cpp)
           │
           ▼
  ┌─────────────────────┐
  │ spec/               │  Live production verified kernels (alignment, bitfields, ABI, std lattice,
  │                     │  Itanium vtable/RTTI/vbase/memptr, atomics, ref-collapse, `<=>`, UB math,
  │                     │  coro frame/state, `_BitInt(1..128)`, `.pcm` BMI, C++23/26 gates,
  │                     │  contracts, pack indexing, mdspan bounds, reflection kind tag,
  │                     │  __cxa_guard, devirt, EH/RTTI gate, switch density, SROA, .nsw,       │
  │                     │  trivial relocation, constexpr EH, erroneous init, inplace_vector/hive)
  │                     │  -> exported DIRECTLY to Lean 4 (487/487 kernel theorems, 0 sorry)     │
  └────────┬────────────┘
           ▼
  ┌─────────────────────┐
  │ options/            │  Canonical immutable LangOptions + CLI matrix + Predefined macros + DiagBag
  └────────┬────────────┘
           ▼
  ┌─────────────────────┐
  │ preproc/            │  8-phase ISO preprocessor (trigraphs, splicing, comments, digraphs,
  │                     │  hide-set blue-paint, #, ##, __VA_OPT__, 64-bit #if, #elifdef/#warning,
  │                     │  #embed, -M/-MM, freestanding + 53 Core C++98–C++26 STL/ABI headers + SDK)
  └────────┬────────────┘
           ▼
  ┌─────────────────────┐
  │ front/              │  ISO C89–C23 (`_BitInt`, `__int128`) + ISO C++98–C++26 (deducing `this`,
  │                     │  `if consteval`, `operator[](i,j)`, `uz`/`zu`, `[[assume]]`, P2900 contracts,
  │                     │  `Ts...[I]`, `_`, `^^T`/`[:r:]`/`template for`, P2786 trivial relocation,
  │                     │  P2795 `[[indeterminate]]`, P3068 `constexpr` EH), `.pcm` BMI & Header API
  └────────┬────────────┘
           ▼
  ┌─────────────────────┐  ┌─────────────────────┐  ┌─────────────────────┐
  │ sema/               │◄─┤ layout/             │  │ abi/                │
  │ Concepts, `<=>`,    │  │ Verified LP64/LLP64/│  │ Itanium C++ ABI     │
  │ deducing `this`,    │  │ ILP32 struct/bitfd  │  │ `_Z` mangler &      │
  │ consteval heap,     │  │ & C-ABI classifier  │  │ `_Z` demangler,     │
  │ reflection/splices  │  │                     │  │ `_ZTV`/`_ZTI`/memptr│
  └────┬───────────┬────┘  └─────────────────────┘  └─────────────────────┘
       │           │
       │           ▼ (--verify-c: pre-optimization!)
       │  ┌─────────────────────┐
       │  │ verify_c/           │  Pre-opt typed C/C++ AST/Sema -> exact QF_BV SMT-LIB (Z3)
       │  │                     │  ISO UB vs -fwrapv, C++26 P2900 pre/post/contract_assert, D-53 receipts
       │  └─────────────────────┘
       ▼
  ┌─────────────────────┐
  │ ir/                 │  Carve SSA IR lowering & `opt_kir` optimizer (SROA ptr_add, `.nsw`, `final`
  │                     │  devirtualization, reachability pruning, C++20 coroutines, `[[assume]]`,
  │                     │  C++26 contracts/reflection, `libcarve_rt` 128-bit, atomics, 2D VLAs, EH)
  └────────┬────────────┘
           ▼
  ┌─────────────────────┐
  │ backend/kova/       │  Direct Kova Wave 16 KIR v0.1 emission (SROA stack_slots, jump tables,
  │                     │  Itanium LSDA `landingpad` + `resume`, in-process libkova ABI 710,
  │                     │  native Mach-O / ELF64 / PE-COFF — ZERO LLVM)
  └────────┬────────────┘
           ▼
  Native Executable / Object (.o, .obj) / Module BMI (.pcm) / Verified KIR (.kir) / Preprocessed (-E)
```

---

## External Compliance & Conformance

We report exact, transparent pass rates across external third-party test suites, real upstream C libraries, differential fuzzing, and our own conformance suite:

| Suite | Scope | Measured Result | Notes |
|---|---|---|---|
| **Official [`c-testsuite`](https://github.com/c-testsuite/c-testsuite)** (`5c727565`, MIT) | 220 external single-exec standard ISO C tests (`tests/external/c-testsuite/`) | **`220/220` (`100.0%`)** (`0` compile errors, `0` runtime diffs) | Verified via pure-Taut `tools/run_c_testsuite --min-pass 220` (`-std=gnu17 -O2 -fcommon`), bit-exact against official `.c.expected` outputs. |
| **GCC `c-torture` Execute Suite** (`tools/run_c_torture`) | 257 torture tests (`tests/external/c_torture/`) + explicit [`tests/external/xfail.yaml`](tests/external/xfail.yaml) & [`tests/external/notapplicable.yaml`](tests/external/notapplicable.yaml) with fail-closed XPASS enforcement | **`257 PASS, 0 FAIL, 0 XFAIL, 0 XPASS, 6 NOTAPPLICABLE`** (`250` bit-exact vs `cc -O2`) | Verified on all 4 CI platforms via pure-Taut `tools/run_c_torture`. |
| **GCC `g++.dg`-Style ISO C++ Suite** (`tools/run_gxx_dg`) | 225 ISO C++98–C++26 execute & negative-flag tests (`tests/external/gxx_dg/`) + explicit `xfail.yaml`/`notapplicable.yaml` | **`225 PASS, 0 FAIL, 0 XFAIL, 0 XPASS, 5 NOTAPPLICABLE`** (`137` bit-exact vs `c++ -O2`) | Verified on all 4 CI platforms via pure-Taut `tools/run_gxx_dg`. |
| **Upstream Unmodified [`SQLite v3.7.17`](https://www.sqlite.org/)** (Public Domain) | 100% unmodified `sqlite3.c` amalgamation (**140,456 LOC**, zero edits) + SQLite driver (`tests/external/sqlite3/`) | **PASS (`== cc -O2`)** | Full native SQL query/aggregation/integrity check bit-exact vs `cc -std=c17 -O2`, plus Win64 PE-COFF `.obj` cross-compile (`953 KB`). |
| **Upstream Unmodified LLVM 23.1.7 `libc++`** (`-stdlib=libc++ -std=c++20` & `-std=c++23`) | All **109/109** top-level unmodified upstream LLVM 23.1.7 `libc++` headers under BOTH `-std=c++20` and `-std=c++23` + **16 native runtime parity suites** (51+ headers: 15-header & 33-header smokes, heap `std::vector`, SSO+heap `std::string`, dynamic `std::span`, `<ranges>`, RAII+EH, 2-TU `-c` link, `map`/`set`/`stack`/`priority_queue`, `atomic`/`complex`/`charconv`/`numbers`/`any`/`optional`/`tuple`/`variant`, `chrono`, `unordered_map`/`unordered_set`/`map<string>`, `list`/`forward_list`/`deque`/`queue`, `tuple`/`random`/`mutex`/`memory`, C++23 `expected`/`optional` monadic/`to_underlying`/`byteswap`/`mdspan`, and 64-bit IEEE-754 STL numerics); full matrix in [`tests/conformance/libcxx_status.md`](tests/conformance/libcxx_status.md) | **`109/109` (`100.0%`) C++20 & `109/109` (`100.0%`) C++23 clean (`0` errors, `0` XFAIL)**; **`16/16` runtime suites bit-exact vs `clang++ -O2`** (`-O0` & `-O2` parity) | Zero edits to upstream `libc++`; zero custom stubs. |
| **ISO C99–C23 / C++98–C++26 Standards Parity & Bidirectional ABI Oracle** (`tools/run_std_parity`, `tools/run_abi_oracle`) | 32 real-execution parity tests (17 C incl. complete C99 `_Complex` & `<complex.h>`, 15 C++) + 9-direction Clang/Carve C & C++ ABI oracle (incl. `_Complex float`/`double` HFA/GPR/stack & 7-FPR exhaustion rollback) | **`32/32` (`31` byte-exact vs `clang`/`clang++ -O2`)** & **`9/9` ABI Oracle ALL PASS** | Verified alongside 4-target cross-compile (`darwin-arm64`, `linux-x86_64`, `linux-arm64`, `windows-x86_64`, `100/100` objects). |
| **Upstream Unmodified [`zlib v1.3.1`](https://github.com/madler/zlib)** (zlib License) | 11 unmodified C translation units (7,073 LOC: `adler32`, `crc32`, `deflate`, `inflate`, `inffast`, `inftrees`, `trees`, `zutil`, `compress`, `uncompr` + harness) | **PASS (`== cc -O2`)** | Multi-TU compiled with `./carve -std=c17 -O2`; bit-exact CRC-32/Adler-32/DEFLATE/streaming inflate vs `cc -O2` & 4-target cross-compile verified. |
| **Upstream Unmodified [`lz4 v1.10.0`](https://github.com/lz4/lz4)** (BSD-2-Clause) | Unmodified `lz4.c` + `lz4.h` (3,713 LOC) default, accelerated, and 4-block streaming compression/decompression | **PASS (`== cc -O2`)** | Multi-TU compiled with `./carve -std=c17 -O2`; 100% bit-exact vs `cc -O2` & 4-arch cross-compile (`darwin-arm64`, `linux-x86_64`, `linux-arm64`, `windows-x86_64`). |
| **Upstream Unmodified [`cJSON`](https://github.com/DaveGamble/cJSON)** (`6d9f2443`, MIT) | 3,512 LOC real open-source C JSON parser/printer (`cJSON.c` + driver, multi-TU) | **PASS (`== cc -O2`)** | Compiled unmodified with `./carve -std=c17 -O2`; 100% bit-exact vs host `cc -O2`. |
| **C++20 `nlohmann`/`fmt` & C++23 `mdspan` Engines** (`rw06`, `rw07`) | Recursive JSON DOM + `consteval` fmt (`rw06`), 64x64 `std::mdspan` Jacobi stencil + `[[assume]]` + `std::expected` + `<bit>` + `<numbers>` (`rw07`) | **PASS (`== c++ -O2/-O3`)** | Both verified 100% bit-exact vs Apple Clang 21.0 (`3.56x–5.10x` faster compile & `30%–46%` lower RSS). |
| **Pure-Taut C Differential Fuzzer** (`tools/run_cfuzz`) | 60 deterministic multi-function randomized C17 programs (structs, arrays, loops, switches, bitwise/shift/ternary) | **`60/60` (`100%`)** | 100% bit-exact 64-bit FNV-1a checksum parity vs host `cc -O2` (or `-O0` vs `-O2` on Windows). |
| **Native C & C++ E2E Conformance** (`tools/run_e2e`) | 259 native tests covering ISO C89–C23 (`_Complex` + `<complex.h>`, `__int128`/`_BitInt`, GNU/MSVC, Multi-TU, unmodified `sqlite3.c`, `zlib`, `lz4`, `cJSON`), ISO C++98–C++26 (coroutines, modules `.pcm`, concepts, `<=>`, NTTPs, `constexpr new`, `char8_t`, virtual inheritance, `__cxa_guard_*`, member pointers, RTTI, multi-try Itanium EH & Win64 `-O2`-sound `SYM_RETURNS_TWICE` SJLJ EH, `libcarve_cxxabi` demangler & `exception_ptr`, `final` devirtualization, direct `ptr<as0>` KIR, **16 unmodified upstream LLVM 23.1.7 `libc++` runtime parity suites** covering 51+ headers incl. `vector`, `string`, `span`, `ranges`, `map`/`set`/`unordered_map`/`unordered_set`, `list`/`forward_list`/`deque`/`queue`, `tuple`/`random`/`mutex`/`memory`, `atomic`/`complex`/`charconv`/`chrono`, C++23 `expected`/`optional` monadic/`to_underlying`/`byteswap`/`mdspan`, 64-bit IEEE-754 STL numerics, RAII+EH, and 2-TU `-c` link, C++23 deducing `this`/`if consteval`/multi-dim `operator[]`/`[[assume]]`/`<expected>`/`<mdspan>`/`<print>`/`<flat_map>`/`<flat_set>`/`<spanstream>`, C++26 P2900 contracts + `--verify-c` Z3 proof/refutation, `Ts...[I]`, `_`, `= delete("reason")`, `^^T`/`^^Enum`/`[:r:]`/`template for`, P3068 `constexpr` exceptions, P2786 trivial relocation, P2795 erroneous init/`[[indeterminate]]`, `<execution>`, `<inplace_vector>`, `<hive>`, `<debugging>`, `<contracts>`), strict negative `-std=`/`-fno-*` gates, `--verify-c` (incl. pointer-slice provenance & watchdog gates), & real-world workloads (`rw01`–`rw09`, `bench_gemm`) | **`259/259` (`100%`)** | Peak runner RSS `< 512 MiB` budget; all real-world C & C++ and upstream `libc++` workloads verified bit-exact `== cc`/`c++ -O2` (`-O0` & `-O2` parity). |
| **Host System SDK Headers** | Real macOS Xcode SDK (`-isystem "$SDK/usr/include"` with `<stdio.h>`, `<stdlib.h>`, `<stdint.h>`, `<string.h>`) | **PASS** | Parses real host system headers natively alongside Architecture A built-in freestanding headers. |

> **Scope Honesty**: Carve implements **Core ISO C89–C23** (`220/220 = 100%` on `c-testsuite`, `257 PASS / 0 XFAIL / 6 NA` on `c-torture`, full C99 `_Complex` arithmetic/ABI/`<complex.h>` bit-exact vs `clang -O2` & `9/9` bidirectional ABI oracle parity, compiles unmodified upstream **140,456-LOC `sqlite3.c`**, `zlib v1.3.1`, `lz4 v1.10.0`, and `cJSON` bit-exact vs `cc -O2`) and **Core ISO C++98–C++26** (`225 PASS / 0 XFAIL / 5 NA` on `g++.dg`, `259/259 = 100%` E2E, `32/32` `run_std_parity`, **53 built-in Core STL/ABI headers**, plus **`109/109` (`100.0%`) unmodified upstream LLVM 23.1.7 `libc++` headers clean under BOTH `-std=c++20` and `-std=c++23` & `16/16` runtime suites — covering 51+ headers incl. `vector`, `string`, `span`, `ranges`, `map`/`set`/`unordered_map`/`unordered_set`, `list`/`forward_list`/`deque`/`queue`, `expected`/`mdspan`/C++23 `optional`/`to_underlying`/`byteswap`, `random`/`mutex`/`tuple`/`memory`, `atomic`/`complex`/`charconv`/`chrono`, IEEE-754 STL numerics, RAII+EH unwinding, and 2-TU `-c` link — bit-exact vs `clang++ -O2`** under `-stdlib=libc++`, plus Windows x86_64 C++ EH via `-O2`-sound `SYM_RETURNS_TWICE` SJLJ with TU-local EH state). Remaining native Win64 `.pdata` `UNW_FLAG_EHANDLER` / cross-DLL EH (upstream Kova `coff_seh.taut` boundary), `libstdc++` self-compilation, and SLP/stencil auto-vectorization + ThinLTO/PGO are transparently tracked in [`docs/CONFORMANCE.md`](docs/CONFORMANCE.md), [`tests/conformance/libcxx_status.md`](tests/conformance/libcxx_status.md), and [`docs/ROADMAP.md`](docs/ROADMAP.md).

---

## Pre-Optimization C Verification (`carve --verify-c`)

Optimizing C compilers routinely erase undefined behavior before downstream analyzers ever see the IR. Carve's `--verify-c` mode translates directly from Carve's **pre-optimization typed C AST & Sema** into exact bit-accurate `QF_BV` SMT-LIB (`z3`), preserving `LangOptions` (`-fwrapv` vs ISO C signed overflow UB) and target integer widths (`LP64` vs `LLP64`):

```c
// tests/verify_c/pick.c
int pick(int a, int b) {
    return a + 1 > a ? (a <= b ? a : b) : a;
}
```

1. **Default ISO C (`-std=c17`, signed overflow is UB)** — catches `a + 1` overflow BEFORE any optimizer can fold `a + 1 > a` to `1`:
   ```bash
   $ ./carve --verify-c -std=c17 --fn pick tests/verify_c/pick.c
   carve --verify-c [tests/verify_c/pick.c] (target=arm64-apple-darwin, wrapv=false, solver=z3-QF_BV, pre-opt AST/Sema)
     REFUTED     pick (ub_signed_overflow) at tests/verify_c/pick.c:2:11: pre-optimization signed 32-bit overflow in `+` [witness: a=2147483647, b=0]
   Summary: proved=0, refuted=1, unknown=0, unsupported=0
   ```
2. **Wraparound Semantics (`-fwrapv`) + Functional Contract** — models two's-complement wraparound and refutes `result <= a && result <= b` with a concrete counterexample (universally characterized across all `2^64` inputs in `CarveMetatheory.verify_c_pick_fwrapv_universal_soundness`):
   ```bash
   $ ./carve --verify-c -std=c17 -fwrapv --fn pick --contract "result <= a && result <= b" tests/verify_c/pick.c
     REFUTED     pick (contract_violation) at tests/verify_c/pick.c:1:1: contract `result <= a && result <= b` refuted by concrete counterexample [witness: a=2147483647, b=-2147483393 -> result=2147483647]
   ```
3. **Clean Pure-C Integer Functions (`tests/verify_c/clean_int_suite.c`)** — **16/16 PROVED** UB-free across the entire `QF_BV` domain. Unsupported constructs (pointers, floats, unbounded loops) **fail closed** as `UNSUPPORTED` with transparent `--json` receipts listing explicit `trust_boundaries`.

---

## Benchmarks: Carve vs Apple Clang 21.0 (Honest Measured Results)

Measured natively on **macOS ARM64 (Apple Silicon)** using Carve's pure-Taut benchmark harness (`tools/bench/main.taut`, zero Python): **3-build median compile time**, **5-run median execution time**, **native binary size**, and **compiler peak RSS** (`/usr/bin/time -l`), with **mandatory 100% bit-for-bit stdout checksum equality** across all **16 comparisons** (`-O2` & `-O3`):

- **Carve**: `carve 0.1.0 (Taut @ 3a961550 + Kova Wave 17 native Mach-O backend @ aef3ec77, zero LLVM)`
- **Host Compiler**: `Apple clang version 21.0.0 (clang-2100.3.34.2)`

### `-O2` Comparison

| Workload | Carve Compile (ms) | Clang Compile (ms) | Compile Speedup | Carve Run Med (ms) | Clang Run Med (ms) | Runtime Ratio | Carve Size (KB) | Clang Size (KB) | Carve RSS (MiB) | Clang RSS (MiB) | Checksum |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `rw01_deflate` (RFC 1951 LZ77+Huffman) | **28.6** | 85.9 | **3.00x** | **2.49** | 2.68 | **0.93x** | 36.4 | **33.3** | **25.3** | 43.9 | BIT-EXACT |
| `rw02_json` (RFC 8259 JSON DOM) | **36.8** | 85.2 | **2.31x** | 2.38 | **2.33** | 1.02x | 36.4 | **33.1** | **28.5** | 44.1 | BIT-EXACT |
| `rw03_crypto` (SHA-256 + ChaCha20 + Poly1305) | **31.4** | 96.1 | **3.06x** | 2.36 | **2.33** | 1.01x | 36.4 | **33.0** | **28.0** | 45.0 | BIT-EXACT |
| `rw04_cxx17_ecs` (C++17 ECS + MI/RTTI/EH) | **64.3** | 98.6 | **1.53x** | **2.54** | 2.63 | **0.97x** | 54.7 | **36.2** | **38.4** | 52.2 | BIT-EXACT |
| `rw05_cxx20_query` (C++20 Concepts/`<=>`/Mini-STL) | **90.2** | 453.6 | **5.03x** | **2.40** | 2.48 | **0.97x** | 56.7 | **54.9** | **76.3** | 115.4 | BIT-EXACT |
| `rw06_cxx20_json_fmt` (C++20 JSON DOM + `consteval` fmt) | **102.7** | 428.5 | **4.17x** | **2.29** | 2.54 | **0.90x** | 52.2 | **38.6** | **75.4** | 107.0 | BIT-EXACT |
| `rw07_cxx23_mdspan` (C++23 `mdspan` Jacobi + `[[assume]]`) | **26.4** | 134.3 | **5.10x** | 5.12 | **3.75** | 1.37x | 36.4 | **32.7** | **33.3** | 61.1 | BIT-EXACT |
| `bench_gemm` (96x96 GEMM + Heapsort + FSM) | **25.0** | 81.6 | **3.26x** | 29.65 | **21.70** | 1.37x | 36.4 | **32.9** | **17.6** | 44.0 | BIT-EXACT |

### `-O3` Comparison

| Workload | Carve Compile (ms) | Clang Compile (ms) | Compile Speedup | Carve Run Med (ms) | Clang Run Med (ms) | Runtime Ratio | Carve Size (KB) | Clang Size (KB) | Carve RSS (MiB) | Clang RSS (MiB) | Checksum |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `rw01_deflate` | **32.8** | 91.9 | **2.80x** | 2.81 | **2.79** | 1.01x | 36.4 | **33.3** | **25.3** | 44.0 | BIT-EXACT |
| `rw02_json` | **40.1** | 90.4 | **2.25x** | **2.56** | 2.61 | **0.98x** | 36.4 | **33.1** | **28.5** | 44.0 | BIT-EXACT |
| `rw03_crypto` | **35.3** | 112.9 | **3.20x** | 2.60 | **2.47** | 1.05x | 36.4 | **33.0** | **28.3** | 45.7 | BIT-EXACT |
| `rw04_cxx17_ecs` | **62.4** | 104.3 | **1.67x** | 2.70 | **2.60** | 1.04x | 54.7 | **36.2** | **38.4** | 51.9 | BIT-EXACT |
| `rw05_cxx20_query` | **93.9** | 428.6 | **4.56x** | **2.49** | 2.51 | **0.99x** | 56.7 | **54.9** | **76.4** | 115.4 | BIT-EXACT |
| `rw06_cxx20_json_fmt` | **107.0** | 380.5 | **3.56x** | **2.07** | 2.23 | **0.93x** | 52.2 | **37.8** | **75.3** | 106.7 | BIT-EXACT |
| `rw07_cxx23_mdspan` | **23.5** | 117.8 | **5.01x** | 4.97 | **3.37** | 1.47x | 36.4 | **32.7** | **33.2** | 61.5 | BIT-EXACT |
| `bench_gemm` | **22.3** | 77.2 | **3.47x** | 20.77 | **19.72** | 1.05x | 36.4 | **32.9** | **17.6** | 43.8 | BIT-EXACT |

**Honest Takeaways**:
- **Where Carve wins**: **ALL `8/8` compile times (`1.53x–5.10x` faster than Apple Clang 21.0 at both `-O2` and `-O3`!)**, **ALL `8/8` compiler peak RSS (`26%–60%` lower memory: `17.6–76.4 MiB` vs `43.8–115.4 MiB`)**, **beats Apple Clang 21.0 runtime on `4/8` workloads at `-O2`** (`rw01` `0.93x`, `rw04` `0.97x`, `rw05` `0.97x`, `rw06` `0.90x`) and **`3/8` at `-O3`** (`rw02` `0.98x`, `rw05` `0.99x`, `rw06` `0.93x`, with `rw01` `1.01x`, `rw04` `1.04x`, `rw03` `1.05x`, `bench_gemm` `1.05x` all within `1%–5%` — **16/16 bit-exact**)!
- **Where Clang/LLVM still wins**: On `rw07_cxx23_mdspan` (`1.37x–1.47x`, where Clang auto-vectorizes the 64-col 5-point `double` stencil with NEON `fadd.2d`/`fmul.2d`), `bench_gemm -O2` (`1.37x`), and slightly tighter native binary sizes (`32.7–38.6 KB` vs `36.4–56.7 KB`). SLP/stencil NEON/AVX2 auto-vectorization + ThinLTO/PGO are tracked in [`docs/ROADMAP.md`](docs/ROADMAP.md).

---

## Standard & CLI Flag Switch Matrix

Carve ships as **`carve`** (ISO C driver) and **`carve++`** (ISO C++ driver; symlink/copy of the same binary):

| Category | Supported Flags & Values |
|---|---|
| **ISO C Standards** | `-std=c89`, `c90`, `iso9899:1990`, `c99`, `iso9899:1999`, `c11`, `iso9899:2011`, `c17`, `c18`, `iso9899:2017`, `c23`, `iso9899:2024`, `c2y`, `-ansi` |
| **GNU C Standards** | `-std=gnu89`, `gnu90`, `gnu99`, `gnu11`, `gnu17`, `gnu18`, `gnu23`, `gnu2y` |
| **ISO C++ Standards** | `-std=c++98`, `c++03`, `c++11`, `c++14`, `c++17`, `c++20`, `c++23`, `c++26`, `-ansi` |
| **GNU C++ Standards** | `-std=gnu++98`, `gnu++03`, `gnu++11`, `gnu++14`, `gnu++17`, `gnu++20`, `gnu++23`, `gnu++26` |
| **Language & Input** | `-x c\|c++\|c-header\|c++-header\|none`, extension inference (`.c`/`.i` vs `.cc`/`.cpp`/`.cxx`/`.C`) |
| **Diagnostics** | `-pedantic`, `-pedantic-errors`, `-Wall`, `-Wextra`, `-Wpedantic`, `-Werror`, `-Werror=<name>`, `-Wno-<name>`, `-fsyntax-only` |
| **Semantics & Dialects** | `-fexceptions`/`-fno-exceptions`, `-frtti`/`-fno-rtti`, `-fconcepts`/`-fno-concepts`, `-fcoroutines`/`-fno-coroutines`, `-fmodules`/`-fno-modules`, `-fchar8_t`/`-fno-char8_t`, `-fcontracts`/`-fno-contracts`, `-fcontract-semantic=ignore\|observe\|enforce\|quick_enforce`, `-freflection`/`-fno-reflection`, `-ffreestanding`/`-fhosted`, `-fwrapv`/`-ftrapv`, `-fno-strict-aliasing`, `-fsigned-char`/`-funsigned-char`, `-fshort-enums`, `-fgnu-keywords`/`-fno-gnu-keywords`, `-fms-extensions`/`-fms-compatibility`, `-ftrigraphs`/`-fno-trigraphs` |
| **C++20 Modules BMI** | `--precompile` (deterministic `.pcm`), `-fmodule-file=M=path.pcm`, `-fprebuilt-module-path=dir` |
| **Pre-Opt Verification** | `--verify-c`, `--fn <name>`, `--contract <expr>`, `--json` |
| **Preprocessor & Deps** | `-E`, `-I`, `-isystem`, `-iquote`, `-idirafter`, `-D`, `-U`, `-include`, `-nostdinc`, `-nostdinc++`, `-stdlib=carve\|libc++\|libstdc++`, `-M`, `-MM`, `-MD`, `-MMD`, `-MF`, `-MT` |
| **Pipeline, Codegen & Link** | `-S` (`.kir`), `-c` (`.o`/`.obj`), `-o`, `-O0`/`-O1`/`-O2`/`-O3`/`-Os`/`-Oz`, `-g`/`-gdwarf-5`, `-fPIC`/`-fPIE`, `-fvisibility=default\|hidden`, `-fcommon`/`-fno-common`, `-pthread`, `-fsanitize=undefined`, `--verify` (`kova check --mode=strict`), `--emit-kir`, `--target`/`-target`, `-L`, `-l`, `-Wl,...`, `-shared`, `-static` |

### Built-in Freestanding & Core STL Headers (Architecture A)

Carve embeds ISO C freestanding/hosted headers (`preproc/include/c/` via `preproc/headers.taut`) and Core C++98–C++26 STL & ABI headers (`preproc/include/cxx/` via `preproc/cxx_headers.taut`) directly into `.rodata` using sandboxed `@embed(...) EmbedDir`:
- **ISO C Freestanding**: `<stddef.h>`, `<stdint.h>`, `<stdbool.h>`, `<stdarg.h>`, `<stdalign.h>`, `<limits.h>`, `<float.h>`, `<iso646.h>`, `<stdckdint.h>`, `<stdatomic.h>`
- **ISO C Hosted Shims**: `<stdio.h>`, `<stdlib.h>`, `<string.h>`, `<math.h>`, `<ctype.h>`, `<assert.h>`, `<locale.h>`, `<inttypes.h>`, `<errno.h>`, `<setjmp.h>`, `<time.h>`, `<wchar.h>`, `<sys/types.h>`, `<fcntl.h>`, `<unistd.h>`, `<io.h>`, `<TargetConditionals.h>` (plus `<cstdio>`, `<cstdlib>`, `<cstring>`, `<cstddef>`, `<cstdint>`, `<climits>`, `<cfloat>`, `<cstdarg>`, `<cassert>`, `<cmath>`, `<ctime>`)
- **Core C++98–C++26 STL & ABI (`53` headers)**: `<new>`, `<typeinfo>`, `<cxxabi.h>` (`abi::__cxa_demangle`), `<utility>` (`std::unreachable`, `std::exchange`, `std::move`, `std::forward`), `<type_traits>` (`is_trivially_relocatable`, `is_replaceable`), `<exception>` (`std::exception_ptr`, `current_exception`, `rethrow_exception`, `uncaught_exceptions`), `<stdexcept>`, `<compare>`, `<concepts>`, `<coroutine>`, `<optional>`, `<expected>`, `<mdspan>`, `<print>`, `<flat_map>`, `<flat_set>`, `<spanstream>`, `<inplace_vector>`, `<hive>`, `<debugging>`, `<contracts>`, `<stacktrace>`, `<meta>`, `<execution>`, `<string>`, `<string_view>`, `<span>`, `<array>`, `<memory>` (`std::trivially_relocate`), `<vector>`, `<deque>`, `<list>`, `<set>`, `<queue>`, `<stack>`, `<bitset>`, `<map>`, `<unordered_map>`, `<tuple>`, `<variant>`, `<functional>`, `<algorithm>`, `<numeric>`, `<ranges>`, `<format>`, `<bit>`, `<numbers>`, `<ratio>`, `<chrono>`, `<source_location>`, `<random>`, `<sstream>`, `<regex>`, `<atomic>`, `<mutex>`, `<thread>` (strictly gated by `-std=` and disabled cleanly under `-nostdinc++`).

---

## 3-Tier Direct-Production Formal Verification (`0 sorry`) & Source Token-Hash Pinning

| Tier / Gate | Tool / Target | Verified Properties | Status |
|---|---|---|---|
| **Tier 1 (SMT Static Proofs)** | `taut check` (unified `D-08` overflow & narrowing) on `spec/`, `layout/`, `options/` + full workspace check across 5 targets | Zero integer overflow, bounds safety, division safety, alignment, Itanium vtable/vbase/memptr/RTTI, `__cxa_guard`, devirtualization, EH/RTTI flag isolation, switch density, SROA field bounds, `.nsw` soundness, coroutine frame/state, `_BitInt(1..128)`, `.pcm` BMI, C++23/26 gates, contracts, pack indexing, `mdspan`, reflection, trivial relocation, `constexpr` EH, erroneous init, `inplace_vector`/`hive` bounds, C++20/23 `libc++` template/lookup/inline-ODR invariants, `--verify-c` pointer-slice provenance merge, and Win64 SJLJ EH dispatch/frame invariants across **10,964+ compiler proofs** (`spec`, `layout`, `options`, `abi` checkfree) | **PASS** |
| **Tier 2 (Model Checking)** | `taut modelcheck proofs/protocols.taut` | **8 compiler protocols / 16 exhaustive & fault-injection models**: Preprocessor hide-set anti-recursion, `#pragma pack` stack, Multi-TU tentative/weak/strong linkage, C11 `_Atomic` CAS loop, C++ RAII exception-unwinding LIFO destructor discipline, Itanium `__cxa_guard` thread-safe static-local once-only initialization, C++26 `std::inplace_vector` fixed-capacity overflow safety, and **Win64 SJLJ C++ EH frame-stack & clear-on-destroy guard safety (`Win64SjljEhState`)** | **PASS** |
| **Tier 3 (Direct-Production Lean 4)** | `taut run tools/verify_lean4/main.taut --backend kova` (plus Lake IDE project `proofs/lean4/lakefile.toml`) | **648/648** theorems exported **DIRECTLY from live production `spec/`** (zero detached mirror copies; synced into `proofs/lean4/TautSpecDefs.lean` for instant Lean 4 LSP / `lake build`) -> `taut verify-proofs --solver lean4` + **175/175** universal theorems in [`proofs/lean4/CarveMetatheory.lean`](proofs/lean4/CarveMetatheory.lean) (incl. C++20/23 `libc++` template/NTTP/member-typedef deferral/using-base/aggregate-init/ODR/cache invariants, `--verify-c` pointer-slice branch-merge soundness, Win64 SJLJ EH strategy partition, clear-on-destroy guard idempotency & Win64 PE-COFF strong-only `@__carve_addr` thunk emission, P2786 trivial relocation, P3068 `constexpr` EH, P2795 erroneous init, P0843 `inplace_vector`, P0447 `hive`, P2558 basic charset, `__cxa_guard`, devirt, switch density, SROA, `.nsw`, C++23/26 gates, `mdspan` injectivity, coroutines, `_BitInt`, `.pcm`, `<=>`, Study §05 UB/`-fwrapv`) — **823 total Lean 4 proofs, `0 sorry`**, standard axioms only | **PASS** |
| **Production-to-Proof Pinning** | `./build/check_pins && ./build/check_pins --self-test` ([`verify/pins.txt`](verify/pins.txt)) | **169/169** modeled production `.taut` functions pinned via comment/whitespace-insensitive SHA-256 canonical token hashes; `--self-test` verifies 1-token drift fails closed | **PASS** |

---

## Nominal Type Safety (`D-54` `type` & `@ffi.repr` Inventory)

Carve eliminates raw-`Int` handle/index/pointer/tag conflation across every compiler phase using **61 nominal `type` handles** (zero-cost distinct newtypes with static `where` refinement invariants; `0` bare `Int`-as-pointer/address sites across all 24 packages) and **31 `@ffi.repr(UInt8)` unit tag enums** (zero raw magic tag constants):

| Package | Nominal `type` Count | Nominal Compiler Types |
|---|---:|---|
| `options/` | 5 | `SourceLine`, `SourceCol`, `DiagCount`, `StdYear`, `DwarfVer` |
| `layout/` | 8 | `ByteSize`, `ByteOffset`, `BitOffset`, `BitCount`, `AlignBytes`, `RegSlotCount`, `StructFieldIdx`, `KovaTargetCode` |
| `preproc/` | 5 | `PpExprPos`, `IncludeDepth`, `SearchSlotIdx`, `MacroCounter`, `ExpandDepth` (+ `@ffi.repr(UInt8)` `PpTokKind`, `PpExprTokKind`) |
| `abi/` | 6 | `VtableSlotIdx`, `VBaseIdx`, `VtableWordOff`, `ThisAdjBytes`, `RttiTypeId`, `AbiWordPtr` |
| `front/` | 10 | `TokPos`, `AstTypeId`, `AstExprId`, `AstStmtId`, `AstDeclId`, `ReqExprId`, `AnonCounter`, `PackAlign`, `HeaderTypeId`, `HeaderExprId` (+ `@ffi.repr(UInt8)` `IntSuffix`, `DeclStepKind`, `RequiresItemKind`, `AccessSpec`, `LambdaDefaultCap`) |
| `sema/` | 10 | `SemaTypeId`, `RecordId`, `EnumId`, `FuncId`, `GlobalId`, `ReflectId`, `ScopeDepth`, `TemplateDepth`, `LambdaId`, `ConstHeapPtr` (+ `@ffi.repr(UInt8)` `ReflectionKind`) |
| `verify_c/` | 2 | `BitWidth`, `SmtSymIdx` |
| `ir/` | 9 | `IrInstId`, `IrAddrId`, `IrBlockId`, `IrParamIdx`, `IrRelocOffset`, `CoroFrameOff`, `CoroStateId`, `StrSymId`, `StaticSymId` (+ `@ffi.repr(UInt8)` `IrGlobalKind`) |
| `backend/kova/` | 6 | `DlHandle`, `FnPtrAddr`, `KovaAbiVer`, `KovaOptCode`, `KirTempId`, `KbcPtrVid` |
| **Total** | **61** | Verified across all 10 compiler packages + `test_distinct_nominal_type_inventory` (Perceus `live=0`) |

---

## Platform Support

| Target | Data Model | Calling Convention | Object Format | CI Status |
|---|---|---|---|---|
| **macOS ARM64** (`darwin-arm64`) | LP64 | AAPCS64 | Mach-O (`kova exe --dynamic`, zero `cc`/`ld`) | `macos-15` |
| **Linux x86_64** (`linux-x86_64`) | LP64 | System V AMD64 | ELF64 (+ 823 Direct-Production Lean 4 proofs) | `ubuntu-24.04` |
| **Linux AArch64** (`linux-arm64`) | LP64 | AAPCS64 | ELF64 | `ubuntu-24.04-arm` |
| **Windows x86_64** (`windows-x86_64`) | LLP64 (`sizeof(long) == 4`) | Win64 | PE-COFF | `windows-2025` |
| Cross-compile targets (`-c --target=...`) | LP64 / LLP64 / ILP32 | AAPCS64 / SysV / Win64 / RV64 / Wasm32 | `darwin-arm64`, `darwin-amd64`, `linux-amd64`, `linux-arm64`, `windows-amd64`, `windows-arm64`, `linux-riscv64`, `wasm32`, `arm32` | Verified |

---

## Quickstart

### Prerequisites
- [Taut](https://github.com/taut-lang/taut) (`taut >= 0.6.1`) & [Kova](https://github.com/taut-lang/kova) (`kova`, `libkova` ABI `>= 710`)
- `z3` (for Tier-1/Tier-2 verification & `--verify-c`), and optionally `lean` (for Tier-3 Lean 4 audits)

### Build `carve` & `carve++`

```bash
taut build cmd/carve/main.taut --backend kova --opt O2 -o carve
ln -sf carve carve++
./carve --version
```

### Compile, Verify & Benchmark

```bash
# Strict ISO C89 / C23 / Core C++20 native compilation
./carve -std=c89 -pedantic-errors -O2 tests/c_conformance/01_c89_core.c -o /tmp/c89 && /tmp/c89
./carve -std=c23 -O2 tests/c_conformance/05_c23_features.c -o /tmp/c23 && /tmp/c23
./carve++ -std=c++20 -O2 tests/cxx_realworld/rw05_cxx20_concepts_ranges_parser.cpp -o /tmp/rw05 && /tmp/rw05

# Compile unmodified upstream MIT cJSON (3,512 LOC) multi-TU
./carve -std=c17 -O2 tests/external/cjson/cJSON.c tests/external/cjson/test_cjson_driver.c -o /tmp/cjson && /tmp/cjson

# Pre-optimization formal C verification (--verify-c)
./carve --verify-c -std=c17 --fn pick tests/verify_c/pick.c
./carve --verify-c -std=c17 -fwrapv --fn pick --contract "result <= a && result <= b" tests/verify_c/pick.c
./carve --verify-c -std=c17 tests/verify_c/clean_int_suite.c

# Run all verification, conformance, fuzzing & benchmark suites (100% Pure Taut)
taut modelcheck proofs/protocols.taut
taut run tools/verify_lean4/main.taut --backend kova
taut test tests/unit_test.taut --backend kova && taut test tests/unit_test.taut --backend aot
taut build tools/check_pins/main.taut --backend kova --opt O2 -o build/check_pins && ./build/check_pins && ./build/check_pins --self-test
taut build tools/run_e2e/main.taut --backend kova --opt O2 -o build/run_e2e && ./build/run_e2e
taut build tools/run_gxx_dg/main.taut --backend kova --opt O2 -o build/run_gxx_dg && ./build/run_gxx_dg --carvexx ./carve++
taut build tools/run_c_testsuite/main.taut --backend kova --opt O2 -o build/run_c_testsuite && ./build/run_c_testsuite --min-pass 220
taut build tools/run_c_torture/main.taut --backend kova --opt O2 -o build/run_c_torture && ./build/run_c_torture
taut build tools/run_cfuzz/main.taut --backend kova --opt O2 -o build/run_cfuzz && ./build/run_cfuzz
taut build tools/bench/main.taut --backend kova --opt O2 -o build/bench && ./build/bench
```

---

## Roadmap

See [`docs/ROADMAP.md`](docs/ROADMAP.md) for the complete M0–M7 North Star roadmap (all finalized ISO C89–C23 & C++98–C++26 standards with strict flag gating, `libcarve_rt` + self-compiling upstream Apache-2.0 `libc++`/`libc++abi`/`libunwind`, GCC `c-torture`/`g++.dg` + `sqlite3.c`/`zlib`/`nlohmann/json`/`fmt`, and beating Clang/LLVM in both compile speed & runtime performance).

---

## License

Apache License 2.0 — see [LICENSE](LICENSE).
