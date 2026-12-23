#include <stdio.h>
int main(void) {
    _BitInt(24) a = 5000000;
    _BitInt(24) b = -1234567;
    unsigned _BitInt(12) u = 4095u;
    u += 5u;
    _BitInt(96) big = ((_BitInt(96))1000000000000LL) * ((_BitInt(96))1000000LL);
    long long hi = (long long)(big / 1000000000LL);
    printf("t282:%d,%u,%lld\n", (int)(a + b), (unsigned)u, hi);
    return 0;
}
