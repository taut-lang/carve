#include <stdio.h>
#include <stdint.h>
union DblBits { double d; uint64_t u; };
int main(void) {
    union DblBits x;
    x.d = -3.75;
    int sign = (int)((x.u >> 63) & 1ULL);
    int exp = (int)((x.u >> 52) & 0x7ffULL) - 1023;
    uint64_t frac = x.u & 0x000fffffffffffffULL;
    printf("t287:%d,%d,%llx\n", sign, exp, (unsigned long long)(frac >> 48));
    return 0;
}
