// carve-dg: exec std=c++20 diff=1 expect=dg234:150
#include <cstdio>
template <typename... Args>
int accum(Args... args) {
    int total = 0;
    ((total += args * 10), ...);
    return total;
}
int main() {
    std::printf("dg234:%d\n", accum(1, 2, 3, 4, 5));
    return 0;
}
