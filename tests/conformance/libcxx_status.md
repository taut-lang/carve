# Upstream LLVM `libc++` Compatibility Matrix (`-stdlib=libc++ -std=c++20` / `-std=c++23`)

Measured against **unmodified upstream LLVM 23.1.7 `libc++` headers** (`/opt/homebrew/opt/llvm/include/c++/v1`, `_LIBCPP_VERSION 230107`) on macOS ARM64 with zero header edits and zero custom stubs (`./carve++ -stdlib=libc++ -std=c++20` and `-std=c++23`).
Carve's fast built-in freestanding/STL headers remain the default (`-stdlib=carve`); `-stdlib=libc++` automatically discovers host `libc++` `c++/v1` include paths (and matching sibling `lib/c++/libc++.dylib` on macOS) and enables GCC/Clang compatibility builtins (`__has_builtin`, `__has_include_next`, `__has_feature`, `__has_attribute`, `_Pragma`, `__is_*` traits, `__remove_*`/`__make_*`/`__decay` type transforms, `__builtin_<math>`, `__atomic_*` / `__atomic_always_lock_free`, `inline namespace __1`, ISO C++ `[temp.inst]/2` lazy class-template member checking/lowering with SFINAE-safe deferred class instantiation, `using typename Base::member;` dependent type-alias propagation, `std::initializer_list` brace-init constructor priority, joint outer+inner generic-lambda pack-fold expansion, ODR-driven dynamic `constexpr` factory-call static member initialization, nested template-id partial specialization matching, CV-aware template overload ranking, variadic lambda parameter pack expansion, floating-point `constexpr` variable templates, C++14 standard UDL suffixes, Itanium `St` standard substitution, template-id source-name mangling, and §5.2.3 key-function vtable/RTTI suppression).

## Summary

| Category | Pass | Total | Rate |
|---|---:|---:|---:|
| **All top-level unmodified upstream LLVM 23.1.7 `libc++` headers (`-std=c++20 -fsyntax-only`, `0` errors)** | **109** | 109 | **100.0%** |
| **All top-level unmodified upstream LLVM 23.1.7 `libc++` headers (`-std=c++23 -fsyntax-only`, `0` errors)** | **109** | 109 | **100.0%** |
| Native runtime E2E (`libcxx_upstream_smoke.cpp`: 15 headers, bit-exact vs `clang++ -O2`) | **15** | 15 | **100.0%** |
| Native runtime E2E (`libcxx_upstream_full_smoke.cpp`: all 33 core headers in one TU, bit-exact vs `clang++ -O2`) | **33** | 33 | **100.0%** |
| **Native runtime container/utility/C++23/IEEE-754/EH/multi-TU parity suites** (`vector`, `string`, dynamic `span`, `ranges`, `eh_raii`, 2-TU `-c` link, `map`/`set`/`stack`/`priority_queue`, `atomic`/`complex`/`charconv`/`numbers`/`any`/`optional`/`tuple`/`variant`, `chrono`, **`unordered_map`/`unordered_set`/`map<string>`**, **`list`/`forward_list`/`deque`/`queue`**, **`tuple`/`random`/`mutex`/`memory`**, **C++23 `expected`/`optional` monadic/`to_underlying`/`byteswap`/`mdspan`**, and **IEEE-754 bit-exact STL algorithm+numeric stress** — all bit-exact vs host `clang++ -O2`, with all 5 new suites verified bit-exact at BOTH `-O0` and `-O2`) | **16** | 16 | **100.0%** |
| Built-in Carve STL headers (default `-stdlib=carve`) | **53** | 53 | **100.0%** |

*(Progression: **M9 -> M10 -> M11** expanded unmodified upstream LLVM 23.1.7 `libc++` passing headers from `54` -> **`109/109` (`100.0%`)** under `-std=c++20`, from `5/109` -> **`109/109` (`100.0%`)** under `-std=c++23`, and from `8` -> `11` -> **`16/16` (`100.0%`)** bit-exact native runtime parity suites covering **51+ unmodified upstream `libc++` headers** at runtime!)*

## Complete 109-Header Sweep (`-stdlib=libc++ -std=c++20` AND `-std=c++23 -fsyntax-only`)

- **Passing (`109 / 109`, `100.0%`, `0` errors under BOTH `-std=c++20` and `-std=c++23`)**:
  - **Core C compatibility & runtime (`29`)**: `<cassert>`, `<ccomplex>`, `<cctype>`, `<cerrno>`, `<cfenv>`, `<cfloat>`, `<cinttypes>`, `<ciso646>`, `<climits>`, `<clocale>`, `<cmath>`, `<csetjmp>`, `<csignal>`, `<cstdalign>`, `<cstdarg>`, `<cstdbool>`, `<cstddef>`, `<cstdint>`, `<cstdio>`, `<cstdlib>`, `<cstring>`, `<ctgmath>`, `<ctime>`, `<cuchar>`, `<cwchar>`, `<cwctype>`, `<initializer_list>`, `<new>`, `<version>`
  - **Containers, views & strings (`21`)**: `<array>`, `<bitset>`, `<deque>`, `<flat_map>`, `<flat_set>`, `<forward_list>`, `<list>`, `<map>`, `<mdspan>`, `<queue>`, `<set>`, `<span>`, `<stack>`, `<string>`, `<string_view>`, `<unordered_map>`, `<unordered_set>`, `<valarray>`, `<vector>`, `<iterator>`, `<ranges>`
  - **Utilities, metaprogramming, errors & memory (`22`)**: `<any>`, `<bit>`, `<compare>`, `<concepts>`, `<coroutine>`, `<exception>`, `<expected>`, `<functional>`, `<limits>`, `<memory>`, `<memory_resource>`, `<optional>`, `<scoped_allocator>`, `<source_location>`, `<stdexcept>`, `<system_error>`, `<tuple>`, `<type_traits>`, `<typeindex>`, `<typeinfo>`, `<utility>`, `<variant>`
  - **Numerics, time, algorithms, formatting & I/O (`27`)**: `<algorithm>`, `<charconv>`, `<chrono>`, `<codecvt>`, `<complex>`, `<execution>`, `<filesystem>`, `<format>`, `<fstream>`, `<iomanip>`, `<ios>`, `<iosfwd>`, `<iostream>`, `<istream>`, `<locale>`, `<numbers>`, `<numeric>`, `<ostream>`, `<print>`, `<random>`, `<ratio>`, `<regex>`, `<sstream>`, `<streambuf>`, `<strstream>`, `<syncstream>`, `<text_encoding>`
  - **Concurrency & synchronization (`10`)**: `<atomic>`, `<barrier>`, `<condition_variable>`, `<future>`, `<latch>`, `<mutex>`, `<semaphore>`, `<shared_mutex>`, `<stop_token>`, `<thread>`
- **Remaining (`0 / 109`)**: None — **100.0%** pass rate across both C++20 and C++23!

## Runtime-Verified Upstream `libc++` Headers (51+ Headers Exercised Natively vs `clang++ -O2`)

| Header | Syntax + Sema (`-std=c++20` & `c++23`) | Native Runtime Verified vs `clang++` | Notes |
|---|---|---|---|
| `<cstddef>`, `<cstdint>`, `<climits>`, `<cfloat>`, `<cstdarg>`, `<cassert>`, `<cstring>`, `<cstdio>`, `<cstdlib>` | **PASS** | Yes | Clean (`0` errors; exercised across all 16 runtime suites) |
| `<new>`, `<initializer_list>`, `<limits>`, `<type_traits>`, `<concepts>`, `<compare>`, `<bit>`, `<utility>` | **PASS** | Yes | Clean (`0` errors; LLVM 23 TMP, `numeric_limits`, `<=>`, `std::exchange`, C++23 `std::to_underlying` & `std::byteswap`) |
| `<expected>`, `<mdspan>` | **PASS** | Yes (**NEW**) | Clean (`0` errors; C++23 `std::expected` monadic + `bad_expected_access<int>` EH; `std::mdspan` static `extents<int,2,3>` + dynamic `dextents<int,2>` + `m[i, j]`, `-O0` & `-O2` bit-exact) |
| `<variant>`, `<optional>`, `<tuple>`, `<any>` | **PASS** | Yes | Clean (`0` errors; C++23 `optional` monadic `.transform`/`.and_then`/`.or_else`, `tuple` `std::apply` + `piecewise_construct` + `forward_as_tuple`, `-O0` & `-O2` bit-exact) |
| `<span>`, `<array>`, `<string_view>`, `<iterator>`, `<memory>`, `<functional>` | **PASS** | Yes | Clean (`0` errors; dynamic `span`, `allocator_traits::rebind_alloc`, `make_unique<T>` & `unique_ptr<int[]>`) |
| `<string>`, `<vector>` | **PASS** | Yes | Clean (`0` errors; SSO+heap, `initializer_list` init, nested vectors, RAII+EH unwind, 2-TU `-c` link) |
| `<list>`, `<forward_list>`, `<deque>`, `<queue>` | **PASS** | Yes (**NEW**) | Clean (`0` errors; `list`/`forward_list` `sort`/`unique`/`reverse`, `deque` `push_front`/`push_back`/`operator[]`, FIFO `std::queue<int>` + `priority_queue`, `-O0` & `-O2` bit-exact) |
| `<unordered_map>`, `<unordered_set>`, `<map>`, `<set>`, `<stack>` | **PASS** | Yes (**NEW**) | Clean (`0` errors; hash tables with `int` & `std::string` keys, structured bindings, `emplace`/`insert`/`erase`/`find`, RB-tree `map`/`set`, `stack`, `-O0` & `-O2` bit-exact) |
| `<random>`, `<mutex>` | **PASS** | Yes (**NEW**) | Clean (`0` errors; `std::mt19937`, `std::uniform_int_distribution`, `std::mutex` + `std::lock_guard`, `-O0` & `-O2` bit-exact) |
| `<algorithm>`, `<numeric>`, `<ranges>` | **PASS** | Yes | Clean (`0` errors; `views::filter\|transform\|take`, `ranges::sort`/`find_if`, `inner_product`, `partial_sum`, `accumulate`, 64-bit IEEE-754 hex bit-exact `-O0` & `-O2`) |
| `<atomic>` | **PASS** | Yes | Clean (`0` errors; `std::atomic<int>` exchange/load/CAS, `std::atomic_flag`, `__atomic_always_lock_free`) |
| `<complex>`, `<cmath>`, `<numbers>`, `<ratio>` | **PASS** | Yes | Clean (`0` errors; `complex<double>` `*=`/`abs`, `std::fma`, C++14 `5.0if` UDL, `std::numbers::pi`, 120+ `__builtin_<math>`) |
| `<charconv>` | **PASS** | Yes | Clean (`0` errors; `std::to_chars` + `std::from_chars` round-trip) |
| `<chrono>` | **PASS** | Yes | Clean (`0` errors; `duration`/`duration_cast`/`floor`/`ceil`/`round`, `time_point`, clocks, C++20 calendar types, `hh_mm_ss`, UDL suffixes) |

## Runtime Reproduction

```bash
# 1–11. Core, Vector, String, Span, Ranges, EH+RAII, 2-TU Link, Map/Set/Stack/PQ, Atomic/Complex/Charconv, Chrono
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_upstream_smoke.cpp -o /tmp/libcxx_smoke && /tmp/libcxx_smoke
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_upstream_full_smoke.cpp -o /tmp/libcxx_full33 && /tmp/libcxx_full33
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_vector_runtime.cpp -o /tmp/libcxx_vec && /tmp/libcxx_vec
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_string_runtime.cpp -o /tmp/libcxx_str && /tmp/libcxx_str
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_span_runtime.cpp -o /tmp/libcxx_span && /tmp/libcxx_span
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_ranges_runtime.cpp -o /tmp/libcxx_ranges && /tmp/libcxx_ranges
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_eh_raii_runtime.cpp -o /tmp/libcxx_eh && /tmp/libcxx_eh
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_containers_runtime.cpp -o /tmp/libcxx_containers && /tmp/libcxx_containers
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_atomic_complex_runtime.cpp -o /tmp/libcxx_ac && /tmp/libcxx_ac
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_chrono_runtime.cpp -o /tmp/libcxx_chrono && /tmp/libcxx_chrono

# 12. NEW: Hash & string-keyed containers (<unordered_map>, <unordered_set>, <map>, <string>) — -O0 & -O2 == clang++ -O2
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_hash_containers_runtime.cpp -o /tmp/libcxx_hash && /tmp/libcxx_hash
# hash:1105,3,1,us=3,1|sm:7,13,2|mp:100,200,2

# 13. NEW: Sequence containers & FIFO queue (<list>, <forward_list>, <deque>, <queue>) — -O0 & -O2 == clang++ -O2
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_seq_containers_runtime.cpp -o /tmp/libcxx_seq && /tmp/libcxx_seq
# seq:ls=302010,3,60|fl=302010|dq=10,20,30,3|q=100,200,2

# 14. NEW: Tuple, Random, Mutex & Unique_ptr (<tuple>, <utility>, <random>, <mutex>, <memory>) — -O0 & -O2 == clang++ -O2
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_tuple_random_mutex_runtime.cpp -o /tmp/libcxx_trm && /tmp/libcxx_trm
# trm:3210,42,7,3992670690,30,99,55,77

# 15. NEW: ISO C++23 (<expected> + EH, <optional> monadic, <utility> to_underlying, <bit> byteswap, <mdspan> extents+dextents+m[i,j])
./carve++ -stdlib=libc++ -std=c++23 -O2 tests/cxx_conformance/libcxx_cxx23_runtime.cpp -o /tmp/libcxx_cxx23 && /tmp/libcxx_cxx23
# cxx23:exp=1,7,0,-1,1,35,1,-100,c=-1|opt=1,43,1,99,u=30,bs=78563412|md=8,2,3,30,50,60

# 16. NEW: Strict 64-bit IEEE-754 STL algorithm & numeric parity (<algorithm>, <numeric>, <vector>, <cmath>) — -O0 & -O2 == clang++ -O2
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_ieee754_stl_runtime.cpp -o /tmp/libcxx_fp && /tmp/libcxx_fp
# fp:bfda1137deef0618,4011f76410888158,4011f76410888158,bff8000000000000,3fd47ae147ae147b
```
