// Unmodified upstream LLVM 23.1.7 libc++ runtime parity test: ISO C++23 standard library features
// Exercises `<expected>` (monadic `.transform`/`.and_then`/`.or_else` + `std::bad_expected_access<int>` EH),
// `<optional>` (C++23 monadic `.transform`/`.and_then`/`.or_else`), `<utility>` (`std::to_underlying`),
// `<bit>` (`std::byteswap`), and `<mdspan>` (static `std::extents<int, 2, 3>`, dynamic `std::dextents<int, 2>`,
// C++23 multidimensional `m[i, j]`, `std::vector` `initializer_list` init), natively under `-stdlib=libc++ -std=c++23`
// at BOTH `-O0` and `-O2` (bit-exact vs `clang++ -stdlib=libc++ -std=c++23 -O2`).
#include <bit>
#include <cstdint>
#include <cstdio>
#include <expected>
#include <mdspan>
#include <optional>
#include <utility>
#include <vector>

enum class Color : int { Red = 10, Green = 20, Blue = 30 };

static std::expected<int, int> safe_div(int a, int b) {
    if (b == 0) return std::unexpected(-1);
    return a / b;
}

int main() {
    // 1. <expected> monadic pipelines & std::bad_expected_access<int> exception unwinding
    auto r1 = safe_div(42, 6);
    auto r2 = safe_div(42, 0);
    auto r3 = r1.transform([](int x) { return x * 10; })
                .and_then([](int x) { return safe_div(x, 2); });
    auto r4 = r2.transform([](int x) { return x * 10; })
                .or_else([](int e) -> std::expected<int, int> { return e * 100; });
    int caught = 0;
    try {
        (void)r2.value();
    } catch (const std::bad_expected_access<int>& ex) {
        caught = ex.error();
    }

    // 2. <optional> C++23 monadic ops, <utility> to_underlying, <bit> byteswap
    std::optional<int> a = 21;
    std::optional<int> b = std::nullopt;
    auto a2 = a.transform([](int x) { return x * 2; })
               .and_then([](int x) -> std::optional<int> { return x + 1; });
    auto b2 = b.transform([](int x) { return x * 2; })
               .or_else([]() -> std::optional<int> { return 99; });
    uint32_t sw = std::byteswap(uint32_t(0x12345678u));

    // 3. <mdspan> static extents + dynamic dextents + C++23 m[i, j] + vector initializer_list
    std::vector<int> buf = {10, 20, 30, 40, 50, 60};
    std::mdspan<int, std::extents<int, 2, 3>> m(buf.data());
    std::mdspan<int, std::dextents<int, 2>> dm(buf.data(), 3, 2);

    std::printf("cxx23:exp=%d,%d,%d,%d,%d,%d,%d,%d,c=%d|opt=%d,%d,%d,%d,u=%d,bs=%08x|md=%zu,%d,%d,%d,%d,%d\n",
                (int)r1.has_value(), r1.value(),
                (int)r2.has_value(), r2.error(),
                (int)r3.has_value(), r3.value(),
                (int)r4.has_value(), r4.value_or(-999),
                caught,
                (int)a2.has_value(), a2.value_or(-1),
                (int)b2.has_value(), b2.value_or(-1),
                std::to_underlying(Color::Blue), sw,
                sizeof(m), (int)m.extent(0), (int)m.extent(1),
                m[0, 2], m[1, 1], dm[2, 1]);
    return 0;
}
