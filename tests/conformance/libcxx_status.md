# Upstream LLVM `libc++` Compatibility Matrix (`-stdlib=libc++ -std=c++20`)

Measured against **unmodified upstream LLVM 23.1.7 `libc++` headers** (`/opt/homebrew/opt/llvm/include/c++/v1`, `_LIBCPP_VERSION 230107`) on macOS ARM64 with zero header edits (`./carve++ -stdlib=libc++ -std=c++20`).
Carve's fast built-in freestanding/STL headers remain the default (`-stdlib=carve`); `-stdlib=libc++` automatically discovers host `libc++` `c++/v1` include paths and enables GCC/Clang compatibility builtins (`__has_builtin`, `__has_include_next`, `__has_feature`, `__has_attribute`, `_Pragma`, `__is_*` traits, `__remove_*`/`__make_*`/`__decay` type transforms, `__builtin_<math>`, `__atomic_*`, `inline namespace __1`, ISO C++ `[temp.inst]/2` lazy class-template member checking/lowering, nested template-id partial specialization matching, Itanium `St` standard substitution, and §5.2.3 key-function vtable/RTTI suppression).

## Summary

| Category | Pass | Total | Rate |
|---|---:|---:|---:|
| Tracked M10 unmodified upstream LLVM 23.1.7 `libc++` headers (`-std=c++20 -fsyntax-only`) | **31** | 31 | **100.0%** |
| Additional core + extended unmodified upstream LLVM 23.1.7 `libc++` headers (`-std=c++20`: `<cmath>`, `<ratio>`, `<exception>`, `<stdexcept>`, `<typeinfo>`, `<typeindex>`, `<deque>`, `<forward_list>`, `<queue>`, `<stack>`, `<unordered_map>`, `<unordered_set>`, `<map>`, `<set>`, `<list>`, `<bitset>`, `<charconv>`, `<numbers>`, `<scoped_allocator>`, `<mutex>`, `<shared_mutex>`) | **21** | 21 | **100.0%** |
| Additional C++23 unmodified upstream LLVM 23.1.7 `libc++` headers (`-std=c++23`: `<limits>`, `<expected>`) | **2** | 2 | **100.0%** |
| **Total unmodified upstream LLVM 23.1.7 `libc++` headers passing (`0` errors)** | **54** | — | — |
| Native runtime E2E (`libcxx_upstream_smoke.cpp`: 15 headers, bit-exact vs `clang++ -O2`) | **15** | 15 | **100.0%** |
| Native runtime E2E (`libcxx_upstream_full_smoke.cpp`: all 33 core headers in one TU, bit-exact vs `clang++ -O2`) | **33** | 33 | **100.0%** |
| Native runtime container/view/EH/multi-TU parity suites (`vector`, `string`, dynamic `span`, `ranges`, `eh_raii`, 2-TU `-c` link — all bit-exact vs `clang++ -O2`) | **6** | 6 | **100.0%** |
| Built-in Carve STL headers (default `-stdlib=carve`) | **53** | 53 | **100.0%** |

## Per-Header Status (31 Tracked M10 + 2 Core Math/Ratio Upstream LLVM 23.1.7 `libc++` Headers)

| Header | Syntax + Sema (`-std=c++20`) | Native Runtime Verified vs `clang++` | Notes |
|---|---|---|---|
| `<cstddef>` | **PASS** | Yes (`std::size_t`, `std::byte`) | Clean (0 errors) |
| `<cstdint>` | **PASS** | Yes (`std::uint8_t`, `std::uint64_t`) | Clean (0 errors) |
| `<climits>` | **PASS** | Yes | Clean (0 errors) |
| `<cfloat>` | **PASS** | Yes (included in 33-header TU) | Clean (0 errors) |
| `<cstdarg>` | **PASS** | Yes (included in 33-header TU) | Clean (0 errors) |
| `<cassert>` | **PASS** | Yes | Clean (0 errors) |
| `<cstring>` | **PASS** | Yes (`std::memset`, `std::memcpy`, `std::strlen`) | Clean (0 errors) |
| `<cstdio>` | **PASS** | Yes (`std::printf`) | Clean (0 errors) |
| `<cstdlib>` | **PASS** | Yes (`std::div`, `std::div_t`) | Clean (0 errors) |
| `<new>` | **PASS** | Yes (Itanium §5.2.3 key-fn + `St` mangling) | Clean (0 errors) |
| `<initializer_list>` | **PASS** | Yes (`sum_init({2, 4, 6, 8, 10}) == 30`) | Clean (0 errors) |
| `<limits>` | **PASS** | Yes (`numeric_limits<int>::max()/digits/is_signed`, `uint8_t::max()`) | Clean (0 errors; `__builtin_popcountg` constexpr folded) |
| `<type_traits>` | **PASS** | Yes (`is_same_v`, `remove_cvref_t`, `is_integral_v`, `is_pointer_v`) | Clean (0 errors across 10k+ LOC of LLVM 23 TMP) |
| `<concepts>` | **PASS** | Yes (`std::integral`, `std::same_as`, constrained templates) | Clean (0 errors) |
| `<compare>` | **PASS** | Yes (`Point::operator<=>` default synthesis) | Clean (0 errors) |
| `<bit>` | **PASS** | Yes (`std::endian::native == std::endian::little`) | Clean (0 errors) |
| `<utility>` | **PASS** | Yes (`std::exchange`, `std::move`, `std::pair`) | Clean (0 errors) |
| `<variant>` | **PASS** | Yes (`std::variant_size_v<std::variant<int, double>> == 2`) | Clean (0 errors; nested pack partial spec) |
| `<optional>` | **PASS** | Yes (`std::optional<int>` default ctor + `has_value()`) | Clean (0 errors) |
| `<span>` | **PASS** | Yes (`std::span<int, 5>` + dynamic `std::span<int>` from `vector`/C-array/`(ptr, count)`, `subspan`/`first`/`last`) | Clean (0 errors; bit-exact vs `clang++ -O2` in `libcxx_span_runtime.cpp`) |
| `<numeric>` | **PASS** | Yes (`std::accumulate`, `std::inner_product`, `std::iota`, `std::midpoint`) | Clean (0 errors) |
| `<array>` | **PASS** | Yes (`std::array<int, 4>` aggregate init + `size()` + `operator[]` + `tuple_size_v`) | Clean (0 errors) |
| `<string_view>` | **PASS** | Yes (`std::basic_string_view<char>` ctor + `size()` + comma-lvalue `operator[]`) | Clean (0 errors) |
| `<tuple>` | **PASS** | Yes (`std::tuple_size_v<std::tuple<int, double, char>> == 3`) | Clean (0 errors; nested pack partial spec) |
| `<iterator>` | **PASS** | Yes (`std::iterator_traits<int*>::value_type`) | Clean (0 errors) |
| `<memory>` | **PASS** | Yes (`std::addressof`, `std::allocator`, `std::allocator_traits`, `std::to_address`) | Clean (0 errors) |
| `<string>` | **PASS** | Yes (`std::string` SSO + heap `> 22`B, `push_back`/`append`/`+=`/`substr`/compare/copy/move/dtor + multi-TU) | Clean (0 errors; bit-exact vs `clang++ -O2` in `libcxx_string_runtime.cpp` & `libcxx_multitu_{a,b}.cpp`) |
| `<vector>` | **PASS** | Yes (`std::vector<int>` + nested `vector<vector<int>>`, `push_back`/`emplace_back`/`reserve`/`resize`/copy/move/range-for/RAII dtors + EH unwind + multi-TU) | Clean (0 errors; bit-exact vs `clang++ -O2` in `libcxx_vector_runtime.cpp`, `libcxx_eh_raii_runtime.cpp`, `libcxx_multitu_{a,b}.cpp`) |
| `<functional>` | **PASS** | Yes (`std::plus<int>`, `std::multiplies<int>`) | Clean (0 errors) |
| `<algorithm>` | **PASS** | Yes (`std::min`, `std::max`, `std::clamp`, `std::ranges::sort`, `std::ranges::find_if` with projections) | Clean (0 errors) |
| `<ranges>` | **PASS** | Yes (`views::filter \| views::transform \| views::take`, `ranges::sort`, `ranges::find_if` + projections) | Clean (0 errors; bit-exact vs `clang++ -O2` in `libcxx_ranges_runtime.cpp`) |
| `<cmath>` *(extra)* | **PASS** | Yes (`std::sqrt`, `std::pow`, `std::floor`, `std::copysign`) | Clean (0 errors; 120+ `__builtin_<math>` builtins) |
| `<ratio>` *(extra)* | **PASS** | Yes (`std::ratio<2, 6>::num == 1`, `den == 3`) | Clean (0 errors; 64-bit integer variable-template folding) |

*(Additional 19 extended unmodified upstream LLVM 23.1.7 headers verified clean with `0` errors under `-stdlib=libc++ -std=c++20 -fsyntax-only`: `<exception>`, `<stdexcept>`, `<typeinfo>`, `<typeindex>`, `<deque>`, `<forward_list>`, `<queue>`, `<stack>`, `<unordered_map>`, `<unordered_set>`, `<map>`, `<set>`, `<list>`, `<bitset>`, `<charconv>`, `<numbers>`, `<scoped_allocator>`, `<mutex>`, `<shared_mutex>`; plus `<limits>` and `<expected>` under `-stdlib=libc++ -std=c++23 -fsyntax-only`.)*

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
```
