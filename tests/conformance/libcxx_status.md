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
| **Native runtime conformance & real-world C++20/C++23 parity suites** (`smoke`, `full33`, `vector`, `string`, dynamic `span`, `ranges`, `eh_raii`, 2-TU `-c` link, `map`/`set`/`stack`/`priority_queue`, `atomic`/`complex`/`charconv`/`numbers`/`any`/`optional`/`tuple`/`variant`, `chrono`, `unordered_map`/`unordered_set`/`map<string>`, `list`/`forward_list`/`deque`/`queue`, `tuple`/`random`/`mutex`/`memory`, C++23 `expected`/`optional`/`to_underlying`/`byteswap`/`mdspan`, IEEE-754 STL stress, `array`/`string`/`vector` SWAR+dot, C++23 `ranges`/`format`/`rtti`, `<sstream>`/`<iostream>`/`<iomanip>`/`<format>`/`<print>`, C++23 `<ranges>` + `<flat_map>`/`<flat_set>`/`<bitset>`/`<valarray>`, `shared_ptr`/`weak_ptr`/`enable_shared_from_this` + `<thread>`/`<future>`/`<condition_variable>`/`<shared_mutex>`, `<regex>`, Deep Itanium EH & RTTI, Real-World `rw10`, **Wave 2 Suite A `<chrono>`/`<ratio>`/`<ctime>`/`<cctype>`/`<cinttypes>`/`<cerrno>`/`<clocale>`/`<cwchar>`/`<cwctype>`**, **Wave 2 Suite B `<latch>`/`<barrier>`/`<semaphore>`/`<stop_token>`/`std::jthread`**, **Wave 2 Suite C `<filesystem>`/`<fstream>`/`<ios>`/`<iosfwd>`/`<istream>`/`<ostream>`/`<streambuf>`/`<locale>`/`<system_error>`**, **Wave 2 Suite D `<coroutine>` (`co_yield` Generator + `co_await`/`co_return` Task + over-aligned `alignas(16)` promise + RAII unwind + `std::noop_coroutine`)**, and **Wave 2 Suite E `<memory_resource>` + 3D `<mdspan>` + `<expected>` + `<print>` + `<source_location>` + `<typeindex>` + `<cfenv>` + `<version>`** — all bit-exact vs host `clang++ 23.1.7 -O2`, with all 18 C++20/C++23 expansion suites verified bit-exact at BOTH `-O0` and `-O2`) | **29** | 29 | **100.0%** |
| Built-in Carve STL headers (default `-stdlib=carve`) | **53** | 53 | **100.0%** |

*(Progression: expanded unmodified upstream LLVM 23.1.7 `libc++` passing headers to **`109/109` (`100.0%`)** under BOTH `-std=c++20` and `-std=c++23`, and expanded bit-exact native runtime parity suites from `16` -> `18` -> `24` -> **`29/29` (`100.0%`)** covering **95 unique unmodified upstream LLVM 23.1.7 `libc++` headers** at runtime!)*

## Complete 109-Header Sweep (`-stdlib=libc++ -std=c++20` AND `-std=c++23 -fsyntax-only`)

- **Passing (`109 / 109`, `100.0%`, `0` errors under BOTH `-std=c++20` and `-std=c++23`)**:
  - **Core C compatibility & runtime (`29`)**: `<cassert>`, `<ccomplex>`, `<cctype>`, `<cerrno>`, `<cfenv>`, `<cfloat>`, `<cinttypes>`, `<ciso646>`, `<climits>`, `<clocale>`, `<cmath>`, `<csetjmp>`, `<csignal>`, `<cstdalign>`, `<cstdarg>`, `<cstdbool>`, `<cstddef>`, `<cstdint>`, `<cstdio>`, `<cstdlib>`, `<cstring>`, `<ctgmath>`, `<ctime>`, `<cuchar>`, `<cwchar>`, `<cwctype>`, `<initializer_list>`, `<new>`, `<version>`
  - **Containers, views & strings (`21`)**: `<array>`, `<bitset>`, `<deque>`, `<flat_map>`, `<flat_set>`, `<forward_list>`, `<list>`, `<map>`, `<mdspan>`, `<queue>`, `<set>`, `<span>`, `<stack>`, `<string>`, `<string_view>`, `<unordered_map>`, `<unordered_set>`, `<valarray>`, `<vector>`, `<iterator>`, `<ranges>`
  - **Utilities, metaprogramming, errors & memory (`22`)**: `<any>`, `<bit>`, `<compare>`, `<concepts>`, `<coroutine>`, `<exception>`, `<expected>`, `<functional>`, `<limits>`, `<memory>`, `<memory_resource>`, `<optional>`, `<scoped_allocator>`, `<source_location>`, `<stdexcept>`, `<system_error>`, `<tuple>`, `<type_traits>`, `<typeindex>`, `<typeinfo>`, `<utility>`, `<variant>`
  - **Numerics, time, algorithms, formatting & I/O (`27`)**: `<algorithm>`, `<charconv>`, `<chrono>`, `<codecvt>`, `<complex>`, `<execution>`, `<filesystem>`, `<format>`, `<fstream>`, `<iomanip>`, `<ios>`, `<iosfwd>`, `<iostream>`, `<istream>`, `<locale>`, `<numbers>`, `<numeric>`, `<ostream>`, `<print>`, `<random>`, `<ratio>`, `<regex>`, `<sstream>`, `<streambuf>`, `<strstream>`, `<syncstream>`, `<text_encoding>`
  - **Concurrency & synchronization (`10`)**: `<atomic>`, `<barrier>`, `<condition_variable>`, `<future>`, `<latch>`, `<mutex>`, `<semaphore>`, `<shared_mutex>`, `<stop_token>`, `<thread>`
- **Remaining (`0 / 109`)**: None — **100.0%** pass rate across both C++20 and C++23!

## Runtime-Verified Upstream `libc++` Headers (95 Unique Headers Exercised Natively vs `clang++ 23.1.7 -O2`)

| Header | Syntax + Sema (`-std=c++20` & `c++23`) | Native Runtime Verified vs `clang++` | Notes |
|---|---|---|---|
| `<cstddef>`, `<cstdint>`, `<climits>`, `<cfloat>`, `<cstdarg>`, `<cassert>`, `<cstring>`, `<cstdio>`, `<cstdlib>` | **PASS** | Yes | Clean (`0` errors; exercised across all 29 runtime suites) |
| `<new>`, `<initializer_list>`, `<limits>`, `<type_traits>`, `<concepts>`, `<compare>`, `<bit>`, `<utility>` | **PASS** | Yes | Clean (`0` errors; LLVM 23 TMP, `numeric_limits`, `<=>`, `std::exchange`, C++23 `std::to_underlying` & `std::byteswap`) |
| `<expected>`, `<mdspan>` | **PASS** | Yes | Clean (`0` errors; C++23 `std::expected` monadic + `bad_expected_access<int>` EH; `std::mdspan` static `extents<int,2,3>` + dynamic `dextents<int,2>` + `m[i, j]`, `-O0` & `-O2` bit-exact) |
| `<variant>`, `<optional>`, `<tuple>`, `<any>` | **PASS** | Yes | Clean (`0` errors; C++23 `optional` monadic `.transform`/`.and_then`/`.or_else`, `tuple` `std::apply` + `piecewise_construct` + `forward_as_tuple`, `-O0` & `-O2` bit-exact) |
| `<span>`, `<array>`, `<string_view>`, `<iterator>`, `<memory>`, `<functional>` | **PASS** | Yes | Clean (`0` errors; dynamic `span`, `allocator_traits::rebind_alloc`, `make_unique<T>`, `unique_ptr<int[]>`, `shared_ptr`/`weak_ptr`/`enable_shared_from_this`) |
| `<string>`, `<vector>` | **PASS** | Yes | Clean (`0` errors; SSO+heap, `initializer_list` init, nested vectors, RAII+EH unwind, 2-TU `-c` link) |
| `<list>`, `<forward_list>`, `<deque>`, `<queue>` | **PASS** | Yes | Clean (`0` errors; `list`/`forward_list` `sort`/`unique`/`reverse`, `deque` `push_front`/`push_back`/`operator[]`, FIFO `std::queue<int>` + `priority_queue`, `-O0` & `-O2` bit-exact) |
| `<unordered_map>`, `<unordered_set>`, `<map>`, `<set>`, `<stack>` | **PASS** | Yes | Clean (`0` errors; hash tables with `int` & `std::string` keys, structured bindings, `emplace`/`insert`/`erase`/`find`, RB-tree `map`/`set`, `stack`, `-O0` & `-O2` bit-exact) |
| `<flat_map>`, `<flat_set>`, `<bitset>`, `<valarray>` | **PASS** | Yes (**NEW**) | Clean (`0` errors; C++23 `std::flat_map`/`std::flat_set` sorted vector-backed maps/sets, `std::bitset<16>` ops/string, `std::valarray<int>` arithmetic & slices, `-O0` & `-O2` bit-exact) |
| `<sstream>`, `<iostream>`, `<iomanip>`, `<format>`, `<print>` | **PASS** | Yes (**NEW**) | Clean (`0` errors; `ostringstream`/`istringstream` + `setw`/`setfill`/`hex`/`fixed`/`setprecision`/`boolalpha`, `std::format` ints/floats/strings/alignment/custom `std::formatter<T>`, `std::println(FILE*, ...)`, linked against host `libc++.1.dylib`, `-O0` & `-O2` bit-exact) |
| `<regex>` | **PASS** | Yes (**NEW**) | Clean (`0` errors; `std::regex` ECMAScript `regex_match`, `regex_search` capture groups, `sregex_iterator`, `regex_replace` with `$1`/`$2`, `-O0` & `-O2` bit-exact) |
| `<thread>`, `<future>`, `<condition_variable>`, `<shared_mutex>`, `<mutex>`, `<random>` | **PASS** | Yes (**NEW**) | Clean (`0` errors; `std::thread`, `std::promise`/`std::future`/`std::async`, `std::condition_variable` notify/wait, `std::shared_mutex` shared/unique locks, `std::mutex`, `std::mt19937`, `-O0` & `-O2` bit-exact) |
| `<typeinfo>`, `<exception>`, `<stdexcept>` | **PASS** | Yes (**NEW**) | Clean (`0` errors; Itanium `__vmi_class_type_info` diamond virtual inheritance `dynamic_cast` & cross-cast, `std::bad_cast`, polymorphic/cv `typeid`, `std::exception_ptr`, `std::nested_exception`, multi-catch base/derived/vbase/const-ref/ptr-conv, `-O0` & `-O2` bit-exact) |
| `<algorithm>`, `<numeric>`, `<ranges>` | **PASS** | Yes (**EXPANDED**) | Clean (`0` errors; C++20/23 `views::filter\|transform\|take\|zip\|enumerate\|chunk\|slide\|join\|adjacent\|zip_transform`, `ranges::fold_left`, `ranges::to<std::vector>`, `ranges::sort`/`find_if`, 64-bit IEEE-754 hex bit-exact `-O0` & `-O2`) |
| `<atomic>` | **PASS** | Yes | Clean (`0` errors; `std::atomic<int>` exchange/load/CAS, `std::atomic_flag`, `__atomic_always_lock_free`) |
| `<complex>`, `<cmath>`, `<numbers>`, `<ratio>` | **PASS** | Yes | Clean (`0` errors; `complex<double>` `*=`/`abs`, `std::fma`, C++14 `5.0if` UDL, `std::numbers::pi`, 120+ `__builtin_<math>`) |
| `<charconv>` | **PASS** | Yes | Clean (`0` errors; `std::to_chars` + `std::from_chars` round-trip) |
| `<chrono>` | **PASS** | Yes (**EXPANDED**) | Clean (`0` errors; `duration`/`duration_cast`/`floor`/`ceil`/`round`, `time_point`, clocks, C++20 calendars `year_month_day_last`/`sys_days`/`weekday`, `hh_mm_ss`, UDL suffixes) |
| `<ctime>`, `<cctype>`, `<cinttypes>`, `<cerrno>`, `<clocale>`, `<cwchar>`, `<cwctype>` | **PASS** | Yes (**WAVE 2**) | Clean (`0` errors; `std::tm`/`strftime`/`difftime`, `isalpha`/`isdigit`/`tolower`, `imaxabs`/`PRIdMAX`, `errno`, `setlocale`, `wcslen`/`iswalpha`/`iswdigit`, `-O0` & `-O2` bit-exact) |
| `<latch>`, `<barrier>`, `<semaphore>`, `<stop_token>` | **PASS** | Yes (**WAVE 2**) | Clean (`0` errors; `std::latch`, `std::barrier` with CTAD lambda completion callback, `std::counting_semaphore`/`binary_semaphore`, `std::stop_source`/`stop_token`/`stop_callback`/`std::jthread`, `-O0` & `-O2` bit-exact) |
| `<filesystem>`, `<fstream>`, `<ios>`, `<iosfwd>`, `<istream>`, `<ostream>`, `<streambuf>`, `<locale>`, `<system_error>` | **PASS** | Yes (**WAVE 2**) | Clean (`0` errors; `std::filesystem::path` normalization/relative/replace_extension/`operator/`/temp-dir file I/O, `std::ofstream`/`std::ifstream` + `std::getline`, `std::locale::classic()`, `std::error_code`, `-O0` & `-O2` bit-exact) |
| `<coroutine>` | **PASS** | Yes (**WAVE 2**) | Clean (`0` errors; `co_yield` Generator + `co_await`/`co_return` Task, over-aligned `alignas(16)` promise, RAII normal & early `destroy()` cleanup, `std::coroutine_handle<Promise>`/`std::noop_coroutine()`, `-O0` & `-O2` bit-exact) |
| `<memory_resource>`, `<source_location>`, `<typeindex>`, `<cfenv>`, `<version>` | **PASS** | Yes (**WAVE 2**) | Clean (`0` errors; `pmr::monotonic_buffer_resource`/`pmr::vector`/`pmr::string`, 3D `<mdspan>` `layout_right` & `layout_left`, `std::source_location::current()` direct & default-arg call-site capture, `std::type_index` hash map, `fegetround`, C++23 feature macros, `-O0` & `-O2` bit-exact) |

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

# 16. Strict 64-bit IEEE-754 STL algorithm & numeric parity (<algorithm>, <numeric>, <vector>, <cmath>) — -O0 & -O2 == clang++ -O2
./carve++ -stdlib=libc++ -std=c++20 -O2 tests/cxx_conformance/libcxx_ieee754_stl_runtime.cpp -o /tmp/libcxx_fp && /tmp/libcxx_fp
# fp:bfda1137deef0618,4011f76410888158,4011f76410888158,bff8000000000000,3fd47ae147ae147b

# 17-18. Array/String/Vector SWAR+Dot & C++23 Ranges/Format/RTTI Foundation — -O0 & -O2 == clang++ -O2
./carve++ -stdlib=libc++ -std=c++23 -O2 tests/cxx_conformance/libcxx_array_string_vector_runtime.cpp -o /tmp/libcxx_asv && /tmp/libcxx_asv
./carve++ -stdlib=libc++ -std=c++23 -O2 tests/cxx_conformance/libcxx_cxx23_ranges_format_rtti_runtime.cpp -o /tmp/libcxx_rfr && /tmp/libcxx_rfr

# 19. NEW: Streams & Formatting (<sstream>, <iostream>, <iomanip>, <format>, <print>) — -O0 & -O2 == clang++ 23.1.7 -O2
./carve++ -stdlib=libc++ -std=c++23 -O2 tests/cxx_conformance/libcxx_streams_format_runtime.cpp -o /tmp/libcxx_sf && /tmp/libcxx_sf
# sf:00002a|3.14|true|123,45.5,hello|i=  42,x=001a,f=3.14,s=abc|pt=(7,-3)|l=ok   ,u=99|pr=42

# 20. NEW: Deep C++23 <ranges> & Containers (<ranges>, <flat_map>, <flat_set>, <bitset>, <valarray>) — -O0 & -O2 == clang++ 23.1.7 -O2
./carve++ -stdlib=libc++ -std=c++23 -O2 tests/cxx_conformance/libcxx_ranges_cxx23_containers_runtime.cpp -o /tmp/libcxx_rc23 && /tmp/libcxx_rc23
# rc23:rng=300,110,200,4,2631,69,6,15,28,25,4|c=11223344,4|1235,4|8,1011001010100110|120,48

# 21. NEW: Concurrency & Smart Pointers (<memory>, <thread>, <future>, <condition_variable>, <shared_mutex>) — -O0 & -O2 == clang++ 23.1.7 -O2
./carve++ -stdlib=libc++ -std=c++23 -O2 tests/cxx_conformance/libcxx_concurrency_smartptr_runtime.cpp -o /tmp/libcxx_csp && /tmp/libcxx_csp
# csp:sp=1,2,42,1,1,99|conc=150,77,43,25,130,260

# 22. NEW: Regular Expressions (<regex>) — -O0 & -O2 == clang++ 23.1.7 -O2
./carve++ -stdlib=libc++ -std=c++23 -O2 tests/cxx_conformance/libcxx_regex_runtime.cpp -o /tmp/libcxx_rx && /tmp/libcxx_rx
# rx:2,1,1,1,item,42,3,148|item:42, code:99, next:7

# 23. NEW: Deep Itanium EH & RTTI (<typeinfo>, <exception>, <stdexcept>) — -O0 & -O2 == clang++ 23.1.7 -O2
./carve++ -stdlib=libc++ -std=c++23 -O2 tests/cxx_conformance/libcxx_deep_eh_rtti_runtime.cpp -o /tmp/libcxx_ehrtti && /tmp/libcxx_ehrtti
# ehrtti:dc=20,30,20,40,1,0,3,0,1|ti=1,1,1,1|cat=1210,77,20,1|eh=1,2,1,0

# 24. Real-World C++23 Corpus Workload (rw10: diamond virtual inheritance + enable_shared_from_this + dynamic_cast + views::zip_transform/adjacent/fold_left + flat_map + std::format/ostringstream + thread/future + nested_exception/exception_ptr)
./carve++ -stdlib=libc++ -std=c++23 -O2 tests/cxx_realworld/rw10_cxx23_format_ranges_rtti.cpp -o /tmp/libcxx_rw10 && /tmp/libcxx_rw10
# rw10:H=115 R=1177 W=175 Q=14.38|hex=0499|rtti=1,1,eh=2,10,live=0

# 25. WAVE 2 Suite A: Calendars, Ratios & C Time/Locale/Wide-Char (<chrono>, <ratio>, <ctime>, <cctype>, <cinttypes>, <cerrno>, <clocale>, <cwchar>, <cwctype>)
./carve++ -stdlib=libc++ -std=c++23 -O2 tests/cxx_conformance/libcxx_chrono_ratio_ctime_runtime.cpp -o /tmp/libcxx_w2a && /tmp/libcxx_w2a
# ctc:1/2,2/3,1/3,3/2|2024-2-29,2025-3,2026-7-4,6,251500|19,2026-07-04 12:30:15,750|7,9876543210,0,5,1

# 26. WAVE 2 Suite B: C++20 Synchronization & Cooperative Cancellation (<latch>, <barrier>, <semaphore>, <stop_token>, std::jthread)
./carve++ -stdlib=libc++ -std=c++23 -O2 tests/cxx_conformance/libcxx_sync_jthread_runtime.cpp -o /tmp/libcxx_w2b && /tmp/libcxx_w2b
# sync:60|33,2|1,1,0,1|7,99

# 27. WAVE 2 Suite C: Filesystem, File Streams, Locale & System Error (<filesystem>, <fstream>, <ios>, <iosfwd>, <istream>, <ostream>, <streambuf>, <locale>, <system_error>)
./carve++ -stdlib=libc++ -std=c++23 -O2 tests/cxx_conformance/libcxx_filesystem_fstream_runtime.cpp -o /tmp/libcxx_w2c && /tmp/libcxx_w2c
# fs:/alpha/gamma/report.tar.gz|gamma/report.tar.gz|report.tar.gz|doc.md|15|hello-fs,12345|1,0|1,1

# 28. WAVE 2 Suite D: C++20 Stackless Coroutines (<coroutine>: co_yield Generator + co_await/co_return Task + alignas(16) promise + RAII unwind + std::noop_coroutine)
./carve++ -stdlib=libc++ -std=c++23 -O2 tests/cxx_conformance/libcxx_coroutine_runtime.cpp -o /tmp/libcxx_w2d && /tmp/libcxx_w2d
# coro:100,10,12,1,32,0

# 29. WAVE 2 Suite E: Advanced C++23 (<memory_resource>, 3D <mdspan>, <expected>, <print>, <source_location>, <typeindex>, <cfenv>, <version>)
./carve++ -stdlib=libc++ -std=c++23 -O2 tests/cxx_conformance/libcxx_cxx23_advanced_runtime.cpp -o /tmp/libcxx_w2e && /tmp/libcxx_w2e
# adv:204,pmr-ok|2424|50,50,1,5|1,33,1,1
```
