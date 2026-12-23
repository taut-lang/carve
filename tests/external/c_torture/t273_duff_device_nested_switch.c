#include <stdio.h>
static int run_duff(int *dst, const int *src, int n) {
    int count = (n + 3) / 4;
    switch (n % 4) {
        case 0: do { *dst++ = *src++ * 3;
        case 3:      *dst++ = *src++ * 3;
        case 2:      *dst++ = *src++ * 3;
        case 1:      *dst++ = *src++ * 3;
                } while (--count > 0);
    }
    return n;
}
int main(void) {
    int src[7] = {1, 2, 3, 4, 5, 6, 7};
    int dst[7] = {0};
    run_duff(dst, src, 7);
    int s = 0;
    for (int i = 0; i < 7; ++i) s += dst[i];
    printf("t273:%d\n", s);
    return 0;
}
