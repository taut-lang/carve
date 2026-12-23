#include <stdio.h>
#include <stdint.h>
struct BigBF {
    uint64_t a : 40;
    uint64_t b : 24;
    int64_t  c : 48;
    uint64_t d : 16;
};
int main(void) {
    struct BigBF x = { 0x123456789aULL, 0xbcdef0ULL, -123456789012LL, 0xfaceU };
    printf("t262:%zu:%llx,%llx,%lld,%llx\n", sizeof(x),
           (unsigned long long)x.a, (unsigned long long)x.b,
           (long long)x.c, (unsigned long long)x.d);
    return 0;
}
