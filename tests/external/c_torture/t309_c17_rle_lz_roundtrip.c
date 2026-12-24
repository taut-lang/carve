#include <stdio.h>
#include <stdint.h>
#include <string.h>

static int rle_enc(const uint8_t *in, int n, uint8_t *out) {
    int o = 0, i = 0;
    while (i < n) {
        uint8_t c = in[i];
        int run = 1;
        while (i + run < n && in[i + run] == c && run < 255) run++;
        out[o++] = (uint8_t)run;
        out[o++] = c;
        i += run;
    }
    return o;
}

static int rle_dec(const uint8_t *in, int n, uint8_t *out) {
    int o = 0;
    for (int i = 0; i + 1 < n; i += 2) {
        int run = in[i];
        uint8_t c = in[i + 1];
        for (int k = 0; k < run; ++k) out[o++] = c;
    }
    return o;
}

int main(void) {
    const uint8_t src[] = "AAAABBBCCDAAEEEEEEEFFGGGG";
    int n = (int)sizeof(src) - 1;
    uint8_t comp[128], dec[128];
    int cn = rle_enc(src, n, comp);
    int dn = rle_dec(comp, cn, dec);
    int eq = (dn == n && memcmp(src, dec, (size_t)n) == 0) ? 1 : 0;
    printf("t309:%d,%d,%d,%d\n", n, cn, dn, eq);
    return 0;
}
