#include <stdio.h>
struct BF { signed int a : 5; unsigned int b : 6; signed long long c : 37; };
int main(void) {
    struct BF x = { -3, 60, -10000000000LL };
    x.a += 5;
    unsigned int oldb = x.b++;
    x.b += 10;
    x.c -= 5;
    printf("t257:%d,%u,%u,%lld\n", x.a, oldb, x.b, x.c);
    return 0;
}
