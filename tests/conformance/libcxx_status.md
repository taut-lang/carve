# Upstream LLVM `libc++` Compatibility Matrix (`-stdlib=libc++ -std=c++20` / `-std=c++23`)

Measured against **unmodified upstream LLVM 23.1.7 `libc++` headers** (`/opt/homebrew/opt/llvm/include/c++/v1`, `_LIBCPP_VERSION 230107`) on macOS ARM64 with zero header edits (`./carve++ -stdlib=libc++ -std=c++20`).
Carve's fast built-in freestanding/STL headers remain the default (`-stdlib=carve`); `-stdlib=libc++` automatically discovers host `libc++` `c++/v1` include paths and enables GCC/Clang compatibility builtins (`__has_builtin`, `__has_include_next`, `__has_feature`, `__has_attribute`, `_Pragma`, `__is_*` traits, `__remove_*`/`__make_*`/`__decay` type transforms, `__builtin_<math>`, `__atomic_*` / `__atomic_always_lock_free`, `inline namespace __1`, ISO C++ `[temp.inst]/2` lazy class-template member checking/lowering, nested template-id partial specialization matching, CV-aware template overload ranking, variadic lambda parameter pack expansion, floating-point `constexpr` variable templates, C++14 standard UDL suffixes, Itanium `St` standard substitution, and §5.2.3 key-function vtable/RTTI suppression).

## Summary

| Category | Pass | Total | Rate |
|---|---:|---:|---:|
| **All top-level unmodified upstream LLVM 23.1.7 `libc++` headers (`-std=c++20 -fsyntax-only`, `0` errors)** | **109** | 109 | **100.0%** |
| Additional `-std=c++23` header body verification (`<expected>`, `<flat_map>`, `<flat_set>`, `<limits>`, `<print>`, `0` errors) | **5** | 5 | **100.0%** |
| Native runtime E2E (`libcxx_upstream_smoke.cpp`: 15 headers, bit-exact vs `clang++ -O2`) | **15** | 15 | **100.0%** |
| Native runtime E2E (`libcxx_upstream_full_smoke.cpp`: all 33 core headers in one TU, bit-exact vs `clang++ -O2`) | **33** | 33 | **100.0%** |
| Native runtime container/view/atomic/complex/chrono/EH/multi-TU parity suites (`vector`, `string`, dynamic `span`, `ranges`, `eh_raii`, 2-TU `-c` link, `map`/`set`/`stack`/`priority_queue`, `atomic`/`complex`/`charconv`/`numbers`/`any`/`optional`/`tuple`/`variant`, `chrono` — all bit-exact vs `clang++ -O2`) | **11** | 11 | **100.0%** |
| Built-in Carve STL headers (default `-stdlib=carve`) | **53** | 53 | **100.0%** |

*(Progression: **M9 -> M10** expanded unmodified upstream LLVM 23.1.7 `libc++` passing headers from **`54` -> `109/109` (`100.0%`)** under `-std=c++20`, **`2` -> `5`** under `-std=c++23`, and **`8` -> `11`** bit-exact native runtime parity suites — achieving complete **100.0%** coverage of all 109 unmodified upstream LLVM 23.1.7 `libc++` C++20 top-level headers!)*

## Complete 109-Header Sweep (`-stdlib=libc++ -std=c++20 -fsyntax-only`)

- **Passing (`109 / 109`, `100.0%`, `0` errors)**:
  - **Core C compatibility & runtime (`29`)**: `<cassert>`, `<ccomplex>`, `<cctype>`, `<cerrno>`, `<cfenv>`, `<cfloat>`, `<cinttypes>`, `<ciso646>`, `<climits>`, `<clocale>`, `<cmath>`, `<csetjmp>`, `<csignal>`, `<cstdalign>`, `<cstdarg>`, `<cstdbool>`, `<cstddef>`, `<cstdint>`, `<cstdio>`, `<cstdlib>`, `<cstring>`, `<ctgmath>`, `<ctime>`, `<cuchar>`, `<cwchar>`, `<cwctype>`, `<initializer_list>`, `<new>`, `<version>`
  - **Containers, views & strings (`21`)**: `<array>`, `<bitset>`, `<deque>`, `<flat_map>`, `<flat_set>`, `<forward_list>`, `<list>`, `<map>`, `<mdspan>`, `<queue>`, `<set>`, `<span>`, `<stack>`, `<string>`, `<string_view>`, `<unordered_map>`, `<unordered_set>`, `<valarray>`, `<vector>`, `<iterator>`, `<ranges>`
  - **Utilities, metaprogramming, errors & memory (`22`)**: `<any>`, `<bit>`, `<compare>`, `<concepts>`, `<coroutine>`, `<exception>`, `<expected>`, `<functional>`, `<limits>`, `<memory>`, `<memory_resource>`, `<optional>`, `<scoped_allocator>`, `<source_location>`, `<stdexcept>`, `<system_error>`, `<tuple>`, `<type_traits>`, `<typeindex>`, `<typeinfo>`, `<utility>`, `<variant>`
  - **Numerics, time, algorithms, formatting & I/O (`27`)**: `<algorithm>`, `<charconv>`, `<chrono>`, `<codecvt>`, `<complex>`, `<execution>`, `<filesystem>`, `<format>`, `<fstream>`, `<iomanip>`, `<ios>`, `<iosfwd>`, `<iostream>`, `<istream>`, `<locale>`, `<numbers>`, `<numeric>`, `<ostream>`, `<print>`, `<random>`, `<ratio>`, `<regex>`, `<sstream>`, `<streambuf>`, `<strstream>`, `<syncstream>`, `<text_encoding>`
  - **Concurrency & synchronization (`10`)**: `<atomic>`, `<barrier>`, `<condition_variable>`, `<future>`, `<latch>`, `<mutex>`, `<semaphore>`, `<shared_mutex>`, `<stop_token>`, `<thread>`
- **Remaining (`0 / 109`)**: None — **100.0%** pass rate!
- **Verified under `-std=c++23 -fsyntax-only` (`0` errors, active C++23 header implementations)**: `<expected>`, `<flat_map>`, `<flat_set>`, `<limits>`, `<print>`.

## Runtime-Verified Upstream `libc++` Headers (42+ Headers Exercised Natively vs `clang++ -O2`)

| Header | Syntax + Sema (`-std=c++20`) | Native Runtime Verified vs `clang++` | Notes |
|---|---|---|---|
| `<cstddef>`, `<cstdint>`, `<climits>`, `<cfloat>`, `<cstdarg>`, `<cassert>`, `<cstring>`, `<cstdio>`, `<cstdlib>` | **PASS** | Yes | Clean (`0` errors; exercised across all 11 runtime suites) |
| `<new>`, `<initializer_list>`, `<limits>`, `<type_traits>`, `<concepts>`, `<compare>`, `<bit>`, `<utility>` | **PASS** | Yes | Clean (`0` errors; LLVM 23 TMP, `numeric_limits`, `operator<=>`, `std::exchange`) |
| `<variant>`, `<optional>`, `<tuple>`, `<any>` | **PASS** | Yes | Clean (`0` errors; `libcxx_atomic_complex_runtime.cpp` + `libcxx_upstream_full_smoke.cpp`) |
| `<span>`, `<array>`, `<string_view>`, `<iterator>`, `<memory>`, `<functional>` | **PASS** | Yes | Clean (`0` errors; dynamic `span`, `allocator_traits::rebind_alloc`, `unique_ptr::operator*`) |
| `<string>`, `<vector>` | **PASS** | Yes | Clean (`0` errors; SSO+heap, nested vectors, RAII+EH unwind, 2-TU `-c` link) |
| `<map>`, `<set>`, `<stack>`, `<queue>` | **PASS** | Yes (**NEW M10**) | Clean (`0` errors; RB-tree `std::map`/`std::set`, `std::stack`, `std::priority_queue` in `libcxx_containers_runtime.cpp`) |
| `<algorithm>`, `<numeric>`, `<ranges>` | **PASS** | Yes | Clean (`0` errors; `views::filter\|transform\|take`, `ranges::sort`/`find_if`, `lower_bound`, `iota`, `accumulate`) |
| `<atomic>` | **PASS** | Yes (**NEW M10**) | Clean (`0` errors; `std::atomic<int>` exchange/load/CAS, `std::atomic_flag`, `__atomic_always_lock_free`) |
| `<complex>`, `<cmath>`, `<numbers>`, `<ratio>` | **PASS** | Yes (**NEW M10**) | Clean (`0` errors; `complex<double>` `*=`/`abs`, C++14 `5.0if` UDL, `std::numbers::pi`, 120+ `__builtin_<math>`) |
| `<charconv>` | **PASS** | Yes (**NEW M10**) | Clean (`0` errors; `std::to_chars` + `std::from_chars` round-trip in `libcxx_atomic_complex_runtime.cpp`) |
| `<chrono>` | **PASS** | Yes (**NEW M10**) | Clean (`0` errors; `duration`/`duration_cast`/`floor`/`ceil`/`round`, `time_point`, `system_clock`/`steady_clock`, `year_month_day`/`sys_days`/`weekday`/`year_month_weekday`/`year_month_weekday_last`, `hh_mm_ss`, `h`/`min`/`s`/`ms`/`us`/`ns`/`y`/`d` literals in `libcxx_chrono_runtime.cpp`) |

## Runtime Reproduction

```bash
# 1. 15-header upstream libc++ runtime smoke (bit-exact vs `clang++ -stdlib=libc++ -std=c++20 -O2`)
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_upstream_smoke.cpp -o /tmp/libcxx_smoke
/tmp/libcxx_smoke
# libcxx:1,1,1,0|1,1,42|2147483647,255,1,31|1|1,1|10,99,25|30|9,2,6

# 2. Full 33-header upstream libc++ single-TU runtime smoke (bit-exact vs `clang++ -stdlib=libc++ -std=c++20 -O2`)
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_upstream_full_smoke.cpp -o /tmp/libcxx_full33
/tmp/libcxx_full33
# libcxx33:1/3|5,32,3,-4|100|30,30,23,15|3,7,10|77|43|5,2,10|5,c,e|0,3,2,1

# 3. Heap-allocating std::vector<T> (push/emplace/reserve/resize/copy/move/nested/RAII dtors, live=0)
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_vector_runtime.cpp -o /tmp/libcxx_vec
/tmp/libcxx_vec
# vec:8,224|8,8,0|138|12,0,1

# 4. std::string (SSO + heap > 22 bytes, push_back/append/+=/substr/compare/copy/move/dtor)
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_string_runtime.cpp -o /tmp/libcxx_str
/tmp/libcxx_str
# str:hi! ok(6)|0123456789abcdefghijklmnopqrstuvwxyz_TAIL(41)|abcdef|hi! ok_end|1,0

# 5. Dynamic-extent std::span<T> (from std::vector, C-array, (ptr, count), subspan/first/last)
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_span_runtime.cpp -o /tmp/libcxx_span
/tmp/libcxx_span
# span:6,21|4,14|3,12|2,3|2,11|5,150

# 6. <ranges> view pipelines (filter | transform | take) + ranges::sort & ranges::find_if with projections
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_ranges_runtime.cpp -o /tmp/libcxx_ranges
/tmp/libcxx_ranges
# ranges:3,56|10,20,30,40|4

# 7. Unmodified upstream libc++ RAII + C++ exception unwinding (0 leaks: live=0, ctors==dtors)
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_eh_raii_runtime.cpp -o /tmp/libcxx_eh
/tmp/libcxx_eh
# eh_raii:109,0|42,49|0,1

# 8. Separate `-c` multi-TU compilation & native link with upstream libc++ std::vector + std::string
./carve++ -stdlib=libc++ -std=c++20 -O2 -c tests/cxx_conformance/libcxx_multitu_a.cpp -o /tmp/libcxx_mt_a.o
./carve++ -stdlib=libc++ -std=c++20 -O2 -c tests/cxx_conformance/libcxx_multitu_b.cpp -o /tmp/libcxx_mt_b.o
c++ /tmp/libcxx_mt_a.o /tmp/libcxx_mt_b.o -o /tmp/libcxx_mt
/tmp/libcxx_mt
# multitu:174|carve_linked_across_multi_tu_boundary(37)

# 9. NEW (M10): Associative & adapter containers (<map>, <set>, <stack>, <queue>, <vector>, <algorithm>, <numeric>)
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_containers_runtime.cpp -o /tmp/libcxx_containers
/tmp/libcxx_containers
# containers:10203040,1050,1,0|4,25,2050711|25,16,3|42,29,15|75,13

# 10. NEW (M10): Atomics, complex, charconv, numbers, any/optional/tuple/variant
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_atomic_complex_runtime.cpp -o /tmp/libcxx_atomic_complex
/tmp/libcxx_atomic_complex
# ext:11,-2,5,2,5|42,0|-7,99|3,31|3141,48291,48291|10,25,1,77|0,1,0

# 11. NEW (M10): <chrono> (durations, casts, clocks, C++20 calendar types, hh_mm_ss & UDL suffixes)
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_chrono_runtime.cpp -o /tmp/libcxx_chrono
/tmp/libcxx_chrono
# chrono:9045,3000,150,2,3,3|250,1|1,2024-3-1,4|2024-11-28,2024-5-27|0,3:42:19.500|1,1:5:30|15
```
