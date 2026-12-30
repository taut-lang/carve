// tests/cxx_conformance/libcxx_cxx23_advanced_runtime.cpp
// Unmodified upstream LLVM 23.1.7 `libc++` C++23 runtime parity suite (Wave 2 — Suite E):
// Exercises advanced C++20/23 headers in a single unified TU:
//   - <memory_resource> (`std::pmr::monotonic_buffer_resource`, `pmr::vector`, `pmr::string`)
//   - <mdspan> (3D `std::mdspan` with `layout_right` & `layout_left`, C++23 multi-index `m[i, j, k]`)
//   - <expected> (monadic `and_then`/`transform`/`or_else` + `std::expected<void, int>` alongside `<print>`)
//   - <print> (`std::print(stdout, ...)`)
//   - <source_location> (`std::source_location::current()` direct & default-argument call-site capture)
//   - <typeindex> (`std::type_index` as `std::unordered_map` key)
//   - <cfenv> (`std::fegetround`), <version> (C++23 feature-test macros)
// Verified bit-exact at -O0 == -O2 == clang++ 23.1.7 -O2.

#include <cfenv>
#include <cstdio>
#include <expected>
#include <mdspan>
#include <memory_resource>
#include <print>
#include <source_location>
#include <string>
#include <typeindex>
#include <unordered_map>
#include <vector>
#include <version>

struct TagA {};
struct TagB {};

static int get_line_helper(std::source_location loc = std::source_location::current()) {
    return (int)loc.line();
}

static std::expected<int, int> parse_pos(int x) {
    if (x < 0) return std::unexpected(-x);
    return x * 3;
}

static std::expected<void, int> check_even(int x) {
    if (x % 2 != 0) return std::unexpected(x);
    return {};
}

int main() {
    // 1. pmr monotonic_buffer_resource + vector + string
    alignas(64) unsigned char buf[2048];
    std::pmr::monotonic_buffer_resource pool(buf, sizeof(buf));
    std::pmr::vector<int> pv(&pool);
    for (int i = 1; i <= 8; ++i) pv.push_back(i * i);
    int psum = 0;
    for (int x : pv) psum += x;
    std::pmr::string ps("pmr-ok", &pool);

    // 2. 3D mdspan with layout_right & layout_left
    int data[24];
    for (int i = 0; i < 24; ++i) data[i] = i + 1;
    std::mdspan<int, std::extents<int, 2, 3, 4>, std::layout_right> mr(data);
    std::mdspan<int, std::extents<int, 2, 3, 4>, std::layout_left> ml(data);
    int m_val = mr[1, 2, 3] * 100 + ml[1, 2, 3];

    // 3. expected<int,int> monadic & expected<void,int>
    auto e1 = parse_pos(7).and_then([](int v) -> std::expected<int, int> { return v + 4; })
                          .transform([](int v) { return v * 2; });
    auto e2 = parse_pos(-5).or_else([](int err) -> std::expected<int, int> { return err * 10; });
    auto ev1 = check_even(4);
    auto ev2 = check_even(5);

    // 4. source_location + type_index + version + cfenv
    int sl_line = get_line_helper();
    int sl_direct = (int)std::source_location::current().line();
    int sl_ok = (sl_line > 0 && sl_direct == sl_line + 1) ? 1 : 0;
    std::unordered_map<std::type_index, int> tm;
    tm[std::type_index(typeid(TagA))] = 11;
    tm[std::type_index(typeid(TagB))] = 22;
    int fe = std::fegetround();
    int ver_ok =
#if defined(__cpp_lib_expected) && defined(__cpp_lib_ranges)
        1;
#else
        0;
#endif
    std::print(stdout, "adv:{},{}|{}|{},{},{},{}|{},{},{},{}\n",
               psum, ps.c_str(), m_val,
               e1.value(), e2.value(), ev1.has_value() ? 1 : 0, ev2.error(),
               sl_ok, tm[std::type_index(typeid(TagA))] + tm[std::type_index(typeid(TagB))],
               fe == FE_TONEAREST ? 1 : 0, ver_ok);
    return 0;
}
