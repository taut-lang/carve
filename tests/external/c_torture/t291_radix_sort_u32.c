#include <stdio.h>
#include <stdint.h>
static void radix_sort(uint32_t *a, int n) {
    uint32_t tmp[32];
    for (int sh = 0; sh < 32; sh += 8) {
        int cnt[256] = {0};
        for (int i = 0; i < n; ++i) cnt[(a[i] >> sh) & 255u]++;
        int sum = 0;
        for (int b = 0; b < 256; ++b) { int c = cnt[b]; cnt[b] = sum; sum += c; }
        for (int i = 0; i < n; ++i) tmp[cnt[(a[i] >> sh) & 255u]++] = a[i];
        for (int i = 0; i < n; ++i) a[i] = tmp[i];
    }
}
int main(void) {
    uint32_t a[12] = { 999999u, 3u, 65536u, 0u, 12345678u, 42u, 65535u, 1u, 1000u, 7u, 99999u, 256u };
    radix_sort(a, 12);
    int sorted = 1;
    uint32_t h = 0;
    for (int i = 0; i < 12; ++i) {
        if (i > 0 && a[i - 1] > a[i]) sorted = 0;
        h = h * 31u + a[i];
    }
    printf("t291:%d,%u,%u,%08x\n", sorted, a[0], a[11], h);
    return 0;
}
