#include <stdio.h>
#include <stdint.h>
#include <stddef.h>

static uint32_t crc32c_slow(const uint8_t *p, size_t n) {
    uint32_t c = 0xFFFFFFFFu;
    for (size_t i = 0; i < n; ++i) {
        c ^= p[i];
        for (int b = 0; b < 8; ++b) {
            c = (c & 1u) ? ((c >> 1) ^ 0x82F63B78u) : (c >> 1);
        }
    }
    return c ^ 0xFFFFFFFFu;
}

static size_t enc_vi(uint64_t v, uint8_t *out) {
    size_t n = 0;
    while (v >= 0x80u) { out[n++] = (uint8_t)((v & 0x7Fu) | 0x80u); v >>= 7; }
    out[n++] = (uint8_t)v;
    return n;
}

static size_t dec_vi(const uint8_t *in, uint64_t *out) {
    uint64_t a = 0;
    unsigned sh = 0;
    for (size_t i = 0; i < 10; ++i) {
        a |= (uint64_t)(in[i] & 0x7Fu) << sh;
        if ((in[i] & 0x80u) == 0) { *out = a; return i + 1; }
        sh += 7;
    }
    return 0;
}

int main(void) {
    int64_t vals[6] = { 0, -1, 127, -128, 123456789LL, -9876543210LL };
    uint8_t buf[128];
    size_t off = 0;
    for (int i = 0; i < 6; ++i) {
        uint64_t zz = ((uint64_t)vals[i] << 1) ^ (uint64_t)(vals[i] >> 63);
        off += enc_vi(zz, buf + off);
    }
    uint32_t crc = crc32c_slow(buf, off);
    size_t r = 0;
    int eq = 1;
    for (int i = 0; i < 6; ++i) {
        uint64_t zz = 0;
        r += dec_vi(buf + r, &zz);
        int64_t d = (int64_t)((zz >> 1) ^ (uint64_t)(-(int64_t)(zz & 1u)));
        if (d != vals[i]) eq = 0;
    }
    printf("t294:%zu,%d,%08x\n", off, eq && r == off, crc);
    return 0;
}
