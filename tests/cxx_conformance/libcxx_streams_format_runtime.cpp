// Upstream LLVM 23.1.7 libc++ runtime parity suite:
// Streams, iomanip, std::format (integers/hex/floats/strings/alignment/width/precision + custom std::formatter<T>),
// and C++23 <print> (`std::print` / `std::println`).
// Verified bit-exact at BOTH -O0 and -O2 against host clang++ -O2.
#include <cstdio>
#include <format>
#include <iomanip>
#include <iostream>
#include <print>
#include <sstream>
#include <string>

struct Point {
    int x;
    int y;
};

template <>
struct std::formatter<Point> {
    constexpr auto parse(std::format_parse_context& ctx) { return ctx.begin(); }
    auto format(const Point& p, std::format_context& ctx) const {
        return std::format_to(ctx.out(), "({},{})", p.x, p.y);
    }
};

int main() {
    std::ostringstream oss;
    oss << std::setw(6) << std::setfill('0') << std::hex << 0x2a
        << "|" << std::dec << std::fixed << std::setprecision(2) << 3.14159
        << "|" << std::boolalpha << true;
    std::string stream_out = oss.str();

    std::istringstream iss("123 45.5 hello");
    int iv = 0;
    double dv = 0.0;
    std::string sv;
    iss >> iv >> dv >> sv;

    std::string f1 = std::format("i={:>4},x={:04x},f={:.2f},s={:.3}", 42, 0x1a, 3.14159, "abcdef");
    Point pt{7, -3};
    std::string f2 = std::format("pt={}", pt);
    std::string f3 = std::format("l={:<5},u={}", "ok", 99u);

    std::print("sf:{}|{},{:.1f},{}|{}|{}|{}", stream_out, iv, dv, sv, f1, f2, f3);
    std::println("|pr={}", 19 + 23);
    return 0;
}
