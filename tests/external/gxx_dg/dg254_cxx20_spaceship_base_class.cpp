// carve-dg: exec std=c++20 diff=1 expect=dg254:1,1,0,1
#include <cstdio>
#include <compare>
struct KeyBase {
    int hi;
    auto operator<=>(const KeyBase&) const = default;
};
struct FullKey : KeyBase {
    int lo;
    auto operator<=>(const FullKey&) const = default;
};
int main() {
    FullKey a{{1}, 10}, b{{1}, 20}, c{{2}, 5};
    std::printf("dg254:%d,%d,%d,%d\n", a < b ? 1 : 0, b < c ? 1 : 0, c < a ? 1 : 0, a == a ? 1 : 0);
    return 0;
}
