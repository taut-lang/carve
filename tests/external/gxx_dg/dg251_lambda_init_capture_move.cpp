// carve-dg: exec std=c++20 diff=1 expect=dg251:10,15,25
#include <cstdio>
#include <utility>
struct MoveOnly {
    int v;
    MoveOnly(int x) : v(x) {}
    MoveOnly(const MoveOnly&) = delete;
    MoveOnly(MoveOnly&& o) noexcept : v(o.v) { o.v = 0; }
};
int main() {
    MoveOnly m(10);
    auto fn = [u = std::move(m)](int d) mutable { int prev = u.v; u.v += d; return prev; };
    int a = fn(5);
    int b = fn(10);
    int c = fn(0);
    std::printf("dg251:%d,%d,%d\n", a, b, c);
    return 0;
}
