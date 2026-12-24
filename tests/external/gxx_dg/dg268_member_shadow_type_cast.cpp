// carve-dg: exec std=c++20 diff=1 expect=dg268:1,13
#include <cstdio>

struct Mask { int flag; int bits; };

static int check_shadow(Mask Mask, int x) {
    int ok = (Mask.flag && (x & 1));
    int m = (x & 15) + Mask.bits;
    return ok * 100 + m;
}

int main() {
    Mask m{1, 8};
    int r = check_shadow(m, 5);
    std::printf("dg268:%d,%d\n", r / 100, r % 100);
    return 0;
}
