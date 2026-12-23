// carve-dg: exec std=c++20 diff=1 expect=dg265:10,7
#include <cstdio>

struct Im { int re; int im; };
constexpr Im operator""if(unsigned long long v) noexcept { return Im{0, static_cast<int>(v)}; }
constexpr Im operator+(Im a, Im b) noexcept { return Im{a.re + b.re, a.im + b.im}; }

int main() {
    Im z = Im{10, 0} + 7if;
    std::printf("dg265:%d,%d\n", z.re, z.im);
    return 0;
}
