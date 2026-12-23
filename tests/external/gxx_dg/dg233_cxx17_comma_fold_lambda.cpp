// carve-dg: exec std=c++20 diff=1 expect=dg233:55
#include <cstdio>
template <typename... Args>
int sum_squares(Args... args) {
    int total = 0;
    ([&](auto x) { total += (int)(x * x); }(args), ...);
    return total;
}
int main() {
    std::printf("dg233:%d\n", sum_squares(1, 2, 3, 4, 5));
    return 0;
}
