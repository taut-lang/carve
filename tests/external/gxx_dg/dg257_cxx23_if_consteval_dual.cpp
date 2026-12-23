// carve-dg: exec std=c++23 diff=1 expect=dg257:100,200
#include <cstdio>
constexpr int pick_path(int x) {
    if consteval { return x * 10; }
    else { return x * 20; }
}
constexpr int CT_VAL = pick_path(10);
int main() {
    volatile int n = 10;
    int rt = pick_path((int)n);
    std::printf("dg257:%d,%d\n", CT_VAL, rt);
    return 0;
}
