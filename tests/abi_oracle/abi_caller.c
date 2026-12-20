#include "abi_types.h"
#include <stdio.h>
#include <string.h>
#if !defined(_WIN32)
extern void *mmap(void *addr, size_t len, int prot, int flags, int fd, long long offset);
extern int mprotect(void *addr, size_t len, int prot);
extern int munmap(void *addr, size_t len);
extern int getpagesize(void);
#define ORACLE_PROT_NONE  0x00
#define ORACLE_PROT_READ  0x01
#define ORACLE_PROT_WRITE 0x02
#define ORACLE_MAP_PRIVATE 0x02
#if defined(__APPLE__)
#define ORACLE_MAP_ANON 0x1000
#else
#define ORACLE_MAP_ANON 0x20
#endif
#endif

/* True external callbacks defined in caller TU (NOT in abi_callee.c!) */
static struct S3 caller_cb_s3(struct S3 x) {
    struct S3 r = { (uint8_t)(x.a + 10), (uint8_t)(x.b + 20), (uint8_t)(x.c + 30) };
    return r;
}

static struct S7 caller_cb_s7(struct S7 x) {
    x.d[0] = (uint8_t)(x.d[0] + 10);
    x.d[6] = (uint8_t)(x.d[6] + 20);
    return x;
}

static struct S8 caller_cb_s8(struct S8 x) {
    struct S8 r = { x.a + 500, x.b + 600 };
    return r;
}

static uint64_t caller_cb_s24_sum(struct S24 x) {
    return x.a + x.b * 2ULL + x.c * 3ULL;
}

static struct S12 caller_cb_s12(struct S12 x) {
    struct S12 r = { x.a + 11, x.b + 22, x.c + 33 };
    return r;
}

static struct HfaF4Arr caller_cb_hfaf4_arr(struct HfaF4Arr x) {
    struct HfaF4Arr r;
    r.v[0] = x.v[0] * 2.0f;
    r.v[1] = x.v[1] * 2.0f;
    r.v[2] = x.v[2] * 2.0f;
    r.v[3] = x.v[3] * 2.0f;
    return r;
}

static struct S24 caller_cb_s24_echo(struct S24 x) {
    struct S24 r = { x.a + 1000, x.b + 2000, x.c + 3000 };
    return r;
}

static int check_canary(const uint8_t *buf, int n, uint8_t expect, const char *label) {
    for (int i = 0; i < n; i++) {
        if (buf[i] != expect) {
            printf("CANARY_FAIL %s[%d]: got 0x%02x expect 0x%02x\n", label, i, buf[i], expect);
            return 1;
        }
    }
    return 0;
}

int main(void) {
    int fails = 0;

    /* 1B */
    struct S1 s1 = { 41 };
    struct S1 r1 = abi_echo_s1(s1);
    printf("S1=%u\n", (unsigned)r1.a);
    if (r1.a != 42) fails++;

    /* 2B */
    struct S2 s2 = { 10, 20 };
    struct S2 r2 = abi_echo_s2(s2);
    printf("S2=%u,%u\n", (unsigned)r2.a, (unsigned)r2.b);
    if (r2.a != 11 || r2.b != 22) fails++;

    /* 3B with stack canary guards around both input and output! */
    struct { uint8_t pre[8]; struct S3 v; uint8_t post[8]; } c3_in, c3_out;
    memset(c3_in.pre, 0xA5, 8); memset(c3_in.post, 0xA5, 8);
    memset(c3_out.pre, 0x5A, 8); memset(c3_out.post, 0x5A, 8);
    c3_in.v.a = 7; c3_in.v.b = 8; c3_in.v.c = 9;
    c3_out.v = abi_echo_s3(c3_in.v);
    fails += check_canary(c3_in.pre, 8, 0xA5, "S3_in.pre");
    fails += check_canary(c3_in.post, 8, 0xA5, "S3_in.post");
    fails += check_canary(c3_out.pre, 8, 0x5A, "S3_out.pre");
    fails += check_canary(c3_out.post, 8, 0x5A, "S3_out.post");
    printf("S3=%u,%u,%u\n", (unsigned)c3_out.v.a, (unsigned)c3_out.v.b, (unsigned)c3_out.v.c);
    if (c3_out.v.a != 8 || c3_out.v.b != 10 || c3_out.v.c != 12) fails++;

    /* 5B with stack canary guards */
    struct { uint8_t pre[8]; struct S5 v; uint8_t post[8]; } c5_out;
    struct S5 s5 = { { 1, 2, 3, 4, 5 } };
    memset(c5_out.pre, 0xB6, 8); memset(c5_out.post, 0xB6, 8);
    c5_out.v = abi_echo_s5(s5);
    fails += check_canary(c5_out.pre, 8, 0xB6, "S5_out.pre");
    fails += check_canary(c5_out.post, 8, 0xB6, "S5_out.post");
    printf("S5=%u,%u,%u,%u,%u\n", c5_out.v.d[0], c5_out.v.d[1], c5_out.v.d[2], c5_out.v.d[3], c5_out.v.d[4]);
    if (c5_out.v.d[0] != 2 || c5_out.v.d[4] != 10) fails++;

    /* 7B with stack canary guards */
    struct { uint8_t pre[8]; struct S7 v; uint8_t post[8]; } c7_out;
    struct S7 s7 = { { 10, 20, 30, 40, 50, 60, 70 } };
    memset(c7_out.pre, 0xC7, 8); memset(c7_out.post, 0xC7, 8);
    c7_out.v = abi_echo_s7(s7);
    fails += check_canary(c7_out.pre, 8, 0xC7, "S7_out.pre");
    fails += check_canary(c7_out.post, 8, 0xC7, "S7_out.post");
    printf("S7=%u,%u\n", (unsigned)c7_out.v.d[0], (unsigned)c7_out.v.d[6]);
    if (c7_out.v.d[0] != 11 || c7_out.v.d[6] != 77) fails++;

    /* 8B */
    struct S8 s8 = { 100, 200 };
    struct S8 r8 = abi_echo_s8(s8);
    printf("S8=%u,%u\n", r8.a, r8.b);
    if (r8.a != 110 || r8.b != 220) fails++;

    /* 9B with stack canary guards */
    struct { uint8_t pre[8]; struct S9 v; uint8_t post[8]; } c9_out;
    struct S9 s9 = { { 1, 2, 3, 4, 5, 6, 7, 8, 9 } };
    memset(c9_out.pre, 0xD8, 8); memset(c9_out.post, 0xD8, 8);
    c9_out.v = abi_echo_s9(s9);
    fails += check_canary(c9_out.pre, 8, 0xD8, "S9_out.pre");
    fails += check_canary(c9_out.post, 8, 0xD8, "S9_out.post");
    printf("S9=%u,%u\n", (unsigned)c9_out.v.d[0], (unsigned)c9_out.v.d[8]);
    if (c9_out.v.d[0] != 2 || c9_out.v.d[8] != 18) fails++;

    /* 12B with stack canary guards */
    struct { uint8_t pre[8]; struct S12 v; uint8_t post[8]; } c12_out;
    struct S12 s12 = { 1, 2, 3 };
    memset(c12_out.pre, 0xE9, 8); memset(c12_out.post, 0xE9, 8);
    c12_out.v = abi_echo_s12(s12);
    fails += check_canary(c12_out.pre, 8, 0xE9, "S12_out.pre");
    fails += check_canary(c12_out.post, 8, 0xE9, "S12_out.post");
    printf("S12=%u,%u,%u\n", c12_out.v.a, c12_out.v.b, c12_out.v.c);
    if (c12_out.v.a != 101 || c12_out.v.b != 202 || c12_out.v.c != 303) fails++;

    /* 15B with stack canary guards */
    struct { uint8_t pre[8]; struct S15 v; uint8_t post[8]; } c15_out;
    struct S15 s15 = { { 1,2,3,4,5,6,7,8,9,10,11,12,13,14,15 } };
    memset(c15_out.pre, 0xF1, 8); memset(c15_out.post, 0xF1, 8);
    c15_out.v = abi_echo_s15(s15);
    fails += check_canary(c15_out.pre, 8, 0xF1, "S15_out.pre");
    fails += check_canary(c15_out.post, 8, 0xF1, "S15_out.post");
    printf("S15=%u,%u\n", (unsigned)c15_out.v.d[0], (unsigned)c15_out.v.d[14]);
    if (c15_out.v.d[0] != 2 || c15_out.v.d[14] != 30) fails++;

    /* 16B */
    struct S16 s16 = { 11111, 22222 };
    struct S16 r16 = abi_echo_s16(s16);
    printf("S16=%llu,%llu\n", (unsigned long long)r16.a, (unsigned long long)r16.b);
    if (r16.a != 12111 || r16.b != 24222) fails++;

    /* Odd-sized MEMORY aggregates (17B, 19B, 25B) + 24B & 64B by-value parameters */
    struct S17 s17;
    for (int i = 0; i < 17; i++) s17.d[i] = (uint8_t)(i + 1);
    uint64_t sum17 = abi_sum_s17(s17);
    printf("S17=%llu,%u\n", (unsigned long long)sum17, (unsigned)s17.d[0]);
    if (sum17 != 1785 || s17.d[0] != 1) fails++;

    struct S19 s19;
    for (int i = 0; i < 19; i++) s19.d[i] = (uint8_t)(i + 2);
    uint64_t sum19 = abi_sum_s19(s19);
    printf("S19=%llu,%u\n", (unsigned long long)sum19, (unsigned)s19.d[18]);
    if (sum19 != 2660 || s19.d[18] != 20) fails++;

    struct S24 s24 = { 10, 20, 30 };
    uint64_t sum24 = abi_sum_s24(s24);
    struct S24 e24 = abi_echo_s24(s24);
    printf("S24=%llu,%llu|%llu,%llu,%llu\n", (unsigned long long)sum24, (unsigned long long)s24.a,
           (unsigned long long)e24.a, (unsigned long long)e24.b, (unsigned long long)e24.c);
    if (sum24 != 280 || s24.a != 10 || e24.a != 110 || e24.b != 220 || e24.c != 330) fails++;

    struct S25 s25;
    for (int i = 0; i < 25; i++) s25.d[i] = (uint8_t)(i + 1);
    uint64_t sum25 = abi_sum_s25(s25);
    printf("S25=%llu,%u\n", (unsigned long long)sum25, (unsigned)s25.d[24]);
    if (sum25 != 5525 || s25.d[24] != 25) fails++;

    struct S64 s64 = { { 1, 2, 3, 4, 5, 6, 7, 8 } };
    uint64_t sum64 = abi_sum_s64(s64);
    printf("S64=%llu,%llu\n", (unsigned long long)sum64, (unsigned long long)s64.a[0]);
    if (sum64 != 204 || s64.a[0] != 1) fails++;

    /* Packed unaligned double, padded pseudo-HFA, zero-width bitfield + float, 9-byte packed bitfield */
    struct PackedUnalign pu = { 7, 3.25 };
    double pu_r = abi_sum_packed_unalign(pu);
    printf("PACK_UNAL=%.2f\n", pu_r);
    if (pu_r != 13.50) fails++;

    struct PaddedPseudoHfa ph = { 2.0f, 5.0f };
    struct PaddedPseudoHfa phr = abi_echo_padded_hfa(ph);
    printf("PAD_HFA=%d,%.1f,%.1f\n", (int)sizeof(struct PaddedPseudoHfa), phr.a, phr.b);
    if (phr.a != 3.5f || phr.b != 7.5f) fails++;

    struct ZeroBfFloat zbf = { 1.0f, 2.0f };
    struct ZeroBfFloat zbfr = abi_echo_zero_bf_float(zbf);
    printf("ZBF=%.1f,%.1f\n", zbfr.a, zbfr.b);
    if (zbfr.a != 4.0f || zbfr.b != 6.0f) fails++;

    struct BfPack9 bp9;
    bp9.a = 1;
    bp9.b = 0x1122334455667788ULL;
    uint64_t bp9_r = abi_check_bf_pack9(bp9);
    printf("BP9=%d,%llx\n", (int)sizeof(struct BfPack9), (unsigned long long)bp9_r);
    if (bp9_r != (1ULL + (0x1122334455667788ULL ^ 0x0102030405060708ULL))) fails++;

    /* Register-exhaustion rollback (SysV 6-GPR & AAPCS64 8-GPR / 8-FPR) */
    uint64_t rp5 = abi_reg_pressure_gpr5(1, 2, 3, 4, 5, s16, 9);
    uint64_t rp7 = abi_reg_pressure_gpr7(1, 2, 3, 4, 5, 6, 7, s12, 8);
    double rpf = abi_reg_pressure_fpr6(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, (struct HfaF4){ 1.0f, 2.0f, 3.0f, 4.0f }, 7.0);
    printf("REGP=%llu,%llu,%.1f\n", (unsigned long long)rp5, (unsigned long long)rp7, rpf);
    if (rp5 != 2342365ULL || rp7 != 83238ULL || rpf != 1021.0) fails++;

    /* Nested */
    struct Nested n = { { 4, 5, 6 }, 0xAA, 1000 };
    struct Nested rn = abi_echo_nested(n);
    printf("NESTED=%u,%u,%u,%u,%u\n", rn.inner.a, rn.inner.b, rn.inner.c, rn.tag, rn.val);
    if (rn.inner.a != 5 || rn.inner.b != 7 || rn.inner.c != 9 || rn.tag != 0xFF || rn.val != 1077) fails++;

    /* Mixed FP/Int */
    struct MixedFI mfi = { 3.25, 10 };
    struct MixedFI rmfi = abi_echo_mixed_fi(mfi);
    printf("MFI=%.2f,%d\n", rmfi.x, rmfi.y);
    if (rmfi.x != 4.75 || rmfi.y != 52) fails++;

    struct MixedIF mif = { 7, 2.5 };
    struct MixedIF rmif = abi_echo_mixed_if(mif);
    printf("MIF=%d,%.2f\n", rmif.y, rmif.x);
    if (rmif.y != 106 || rmif.x != 5.0) fails++;

    /* HFAs */
    struct HfaF1 rf1 = abi_echo_hfaf1((struct HfaF1){ 1.5f });
    struct HfaF2 rf2 = abi_echo_hfaf2((struct HfaF2){ 1.0f, 2.0f });
    struct HfaF3 rf3 = abi_echo_hfaf3((struct HfaF3){ 1.0f, 2.0f, 3.0f });
    struct HfaF4 rf4 = abi_echo_hfaf4((struct HfaF4){ 1.0f, 2.0f, 3.0f, 4.0f });
    struct HfaF4Arr rfa = abi_echo_hfaf4_arr((struct HfaF4Arr){ { 1.0f, 2.0f, 3.0f, 4.0f } });
    struct HfaF4Nested rfn = abi_echo_hfaf4_nested((struct HfaF4Nested){ { 5.0f, 6.0f }, { 7.0f, 8.0f } });
    struct HfaD1 rd1 = abi_echo_hfad1((struct HfaD1){ 1.0 });
    struct HfaD2 rd2 = abi_echo_hfad2((struct HfaD2){ 1.0, 2.0 });
    struct HfaD3 rd3 = abi_echo_hfad3((struct HfaD3){ 1.0, 2.0, 3.0 });
    struct HfaD4 rd4 = abi_echo_hfad4((struct HfaD4){ 1.0, 2.0, 3.0, 4.0 });
    printf("HFA_F=%.1f|%.1f,%.1f|%.1f,%.1f,%.1f|%.1f,%.1f,%.1f,%.1f\n",
           rf1.a, rf2.a, rf2.b, rf3.a, rf3.b, rf3.c, rf4.a, rf4.b, rf4.c, rf4.d);
    printf("HFA_ARR=%.1f,%.1f,%.1f,%.1f\n", rfa.v[0], rfa.v[1], rfa.v[2], rfa.v[3]);
    printf("HFA_NEST=%.1f,%.1f,%.1f,%.1f\n", rfn.lo.a, rfn.lo.b, rfn.hi.a, rfn.hi.b);
    printf("HFA_D=%.2f|%.2f,%.2f|%.2f,%.2f,%.2f|%.2f,%.2f,%.2f,%.2f\n",
           rd1.a, rd2.a, rd2.b, rd3.a, rd3.b, rd3.c, rd4.a, rd4.b, rd4.c, rd4.d);
    if (rfa.v[0] != 11.0f || rfa.v[3] != 44.0f) fails++;
    if (rfn.lo.a != 6.0f || rfn.hi.b != 12.0f) fails++;
    if (rd4.d != 9.0) fails++;

    /* Bitfields */
    struct BfSysv bfs;
    bfs.b = 1; bfs.c = 77;
    struct BfMulti bfm;
    bfm.a = 5; bfm.b = -3; bfm.c = 300; bfm.tail = 12;
    int bf_res = abi_check_bf_layout(bfs, bfm);
    printf("BF=%d,%d,%d\n", (int)sizeof(struct BfSysv), (int)offsetof(struct BfSysv, c), bf_res);
    if (sizeof(struct BfSysv) != 4 || offsetof(struct BfSysv, c) != 1) fails++;

    /* Unions */
    union U8 u8; u8.p.lo = 100; u8.p.hi = 200;
    union U8 ru8 = abi_echo_u8(u8);
    printf("U8=%u,%u\n", (unsigned)ru8.p.lo, (unsigned)ru8.p.hi);
    if (ru8.p.lo != 103 || ru8.p.hi != 205) fails++;

    union U16 u16; u16.u[0] = 0x1122334455667700ULL; u16.u[1] = 10;
    union U16 ru16 = abi_echo_u16(u16);
    printf("U16=%llx,%llx\n", (unsigned long long)ru16.u[0], (unsigned long long)ru16.u[1]);
    if (ru16.u[0] != 0x88ULL || ru16.u[1] != 0x12345682ULL) fails++;

    /* Indirect function-pointer calls: TRUE external callbacks defined in caller TU + Clang multi-reg caller! */
    struct S3 ir3 = abi_invoke_s3(caller_cb_s3, c3_in.v);
    struct S7 ir7 = abi_invoke_s7(caller_cb_s7, s7);
    struct S8 ir8 = abi_invoke_s8(caller_cb_s8, s8);
    struct S12 ir12_cb = abi_invoke_s12(caller_cb_s12, s12);
    struct HfaF4Arr irfa_cb = abi_invoke_hfaf4_arr(caller_cb_hfaf4_arr, (struct HfaF4Arr){ { 2.0f, 4.0f, 6.0f, 8.0f } });
    struct S12 ir12 = abi_clang_invoke_s12(abi_echo_s12, s12);
    struct HfaF4Arr irfa = abi_clang_invoke_hfaf4_arr(abi_echo_hfaf4_arr, (struct HfaF4Arr){ { 2.0f, 4.0f, 6.0f, 8.0f } });
    uint64_t ir24 = abi_clang_invoke_s24_sum(abi_sum_s24, s24);
#if !defined(__x86_64__) || defined(_WIN32)
    uint64_t ir24d = abi_invoke_s24_direct(caller_cb_s24_sum, s24);
    struct S24 ir24e = abi_invoke_s24_echo(caller_cb_s24_echo, s24);
#else
    uint64_t ir24d = caller_cb_s24_sum(s24);
    struct S24 ir24e = caller_cb_s24_echo(s24);
#endif
    printf("IND=%u,%u,%u|%u,%u|%u,%u|%u,%u,%u|%.1f,%.1f|%llu,%llu|%u,%u,%u|%.1f,%.1f|%llu,%llu,%llu\n",
           ir3.a, ir3.b, ir3.c, (unsigned)ir7.d[0], (unsigned)ir7.d[6],
           ir8.a, ir8.b, ir12.a, ir12.b, ir12.c,
           irfa.v[0], irfa.v[3], (unsigned long long)ir24, (unsigned long long)ir24d,
           ir12_cb.a, ir12_cb.b, ir12_cb.c, irfa_cb.v[0], irfa_cb.v[3],
           (unsigned long long)ir24e.a, (unsigned long long)ir24e.b, (unsigned long long)ir24e.c);
    if (ir3.c != 39 || ir7.d[6] != 90 || ir8.b != 800 || ir12.c != 303 || irfa.v[3] != 48.0f
        || ir24 != 280 || ir24d != 140 || ir12_cb.c != 36 || irfa_cb.v[3] != 16.0f
        || ir24e.a != 1010 || ir24e.c != 3030) fails++;

    /* Hardware PROT_NONE page-guard read-overrun probe: ANY 1-byte overread (caller OR callee copy) triggers immediate SIGSEGV! */
#if !defined(_WIN32)
    {
        size_t pg = (size_t)getpagesize();
        uint8_t *arena = (uint8_t *)mmap(NULL, pg * 2, ORACLE_PROT_READ | ORACLE_PROT_WRITE, ORACLE_MAP_PRIVATE | ORACLE_MAP_ANON, -1, 0);
        if (arena == (uint8_t *)(intptr_t)-1) {
            printf("MMAP_FAIL\n");
            fails++;
        } else if (mprotect(arena + pg, pg, ORACLE_PROT_NONE) != 0) {
            printf("MPROTECT_FAIL\n");
            fails++;
            munmap(arena, pg * 2);
        } else {
            uint8_t *edge = arena + pg;
            struct S3 *p3 = (struct S3 *)(edge - sizeof(struct S3));
            *p3 = c3_in.v;
            struct S3 g3 = abi_echo_s3(*p3);
            struct S3 e3 = abi_load_edge_s3(p3);
            struct S5 *p5 = (struct S5 *)(edge - sizeof(struct S5));
            *p5 = s5;
            struct S5 g5 = abi_echo_s5(*p5);
            struct S5 e5 = abi_load_edge_s5(p5);
            struct S7 *p7 = (struct S7 *)(edge - sizeof(struct S7));
            *p7 = s7;
            struct S7 g7 = abi_echo_s7(*p7);
            struct S7 e7 = abi_load_edge_s7(p7);
            struct S9 *p9 = (struct S9 *)(edge - sizeof(struct S9));
            *p9 = s9;
            struct S9 g9 = abi_echo_s9(*p9);
            struct S9 e9 = abi_load_edge_s9(p9);
            struct S15 *p15 = (struct S15 *)(edge - sizeof(struct S15));
            *p15 = s15;
            struct S15 g15 = abi_echo_s15(*p15);
            struct S15 e15 = abi_load_edge_s15(p15);
            struct S17 *p17 = (struct S17 *)(edge - sizeof(struct S17));
            *p17 = s17;
            uint64_t g17 = abi_sum_s17(*p17);
            uint64_t e17 = abi_load_edge_s17(p17);
            struct S19 *p19 = (struct S19 *)(edge - sizeof(struct S19));
            *p19 = s19;
            uint64_t g19 = abi_sum_s19(*p19);
            uint64_t e19 = abi_load_edge_s19(p19);
            struct S25 *p25 = (struct S25 *)(edge - sizeof(struct S25));
            *p25 = s25;
            uint64_t g25 = abi_sum_s25(*p25);
            uint64_t e25 = abi_load_edge_s25(p25);
            printf("GUARD=%u,%u,%u,%u,%u,%llu,%llu,%llu|EDGE=%u,%u,%u,%u,%u,%llu,%llu,%llu\n",
                   (unsigned)g3.c, (unsigned)g5.d[4], (unsigned)g7.d[6], (unsigned)g9.d[8], (unsigned)g15.d[14],
                   (unsigned long long)g17, (unsigned long long)g19, (unsigned long long)g25,
                   (unsigned)e3.c, (unsigned)e5.d[4], (unsigned)e7.d[6], (unsigned)e9.d[8], (unsigned)e15.d[14],
                   (unsigned long long)e17, (unsigned long long)e19, (unsigned long long)e25);
            if (g3.c != e3.c || g5.d[4] != e5.d[4] || g7.d[6] != e7.d[6] || g9.d[8] != e9.d[8]
                || g15.d[14] != e15.d[14] || g17 != e17 || g19 != e19 || g25 != e25) fails++;
            if (g3.c != 12 || g5.d[4] != 10 || g7.d[6] != 77 || g9.d[8] != 18 || g15.d[14] != 30
                || g17 != 1785 || g19 != 2660 || g25 != 5525) fails++;
            munmap(arena, pg * 2);
        }
    }
#endif

    /* Cross-TU native variadic call into Clang-compiled callee */
    int vas = abi_clang_va_sum(5, 10, 20, 30, 40, 50);
    double vam = abi_clang_va_mixed(3, 1.5, 2.25, 3.75);
    printf("VA=%d,%.2f\n", vas, vam);
    if (vas != 150 || vam != 7.50) fails++;

    /* Cross-TU C99 _Complex ABI interop (pass/return + wrapped HFA + FPR exhaustion rollback) */
    _Complex float rcf = abi_echo_cf(__builtin_complex(2.0f, 3.0f), __builtin_complex(1.0f, -1.0f));
    _Complex double rcd = abi_echo_cd(__builtin_complex(3.0, 4.0), __builtin_complex(1.0, 2.0));
    struct CplxWrapF rwf = abi_echo_cplx_wrap_f((struct CplxWrapF){ __builtin_complex(4.0f, 5.0f) });
    struct CplxWrapD2 rwd2 = abi_echo_cplx_wrap_d2((struct CplxWrapD2){
        __builtin_complex(10.0, 20.0), __builtin_complex(3.0, 5.0)
    });
    double rcfpr = abi_reg_pressure_cplx_fpr7(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, __builtin_complex(2.5, 3.5), 9.0);
    printf("CPLX=%.1f,%.1f|%.1f,%.1f|%.1f,%.1f|%.1f,%.1f,%.1f,%.1f|%.1f\n",
           __real__ rcf, __imag__ rcf, __real__ rcd, __imag__ rcd,
           __real__ rwf.z, __imag__ rwf.z,
           __real__ rwd2.a, __imag__ rwd2.a, __real__ rwd2.b, __imag__ rwd2.b, rcfpr);
    if (__real__ rcf != 1.0f || __imag__ rcf != 5.0f) fails++;
    if (__real__ rcd != -3.5 || __imag__ rcd != 7.5) fails++;
    if (__real__ rwf.z != 4.5f || __imag__ rwf.z != 3.5f) fails++;
    if (__real__ rwd2.a != 13.0 || __imag__ rwd2.b != 15.0) fails++;
    if (rcfpr != 9403.0) fails++;

    return fails;
}
