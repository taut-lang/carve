#include "abi_types.h"

struct S1 abi_echo_s1(struct S1 x) {
    struct S1 r;
    r.a = (uint8_t)(x.a + 1);
    return r;
}

struct S2 abi_echo_s2(struct S2 x) {
    struct S2 r;
    r.a = (uint8_t)(x.a + 1);
    r.b = (uint8_t)(x.b + 2);
    return r;
}

struct S3 abi_echo_s3(struct S3 x) {
    struct S3 r;
    r.a = (uint8_t)(x.a + 1);
    r.b = (uint8_t)(x.b + 2);
    r.c = (uint8_t)(x.c + 3);
    return r;
}

struct S5 abi_echo_s5(struct S5 x) {
    struct S5 r;
    for (int i = 0; i < 5; i++) r.d[i] = (uint8_t)(x.d[i] + i + 1);
    return r;
}

struct S7 abi_echo_s7(struct S7 x) {
    struct S7 r;
    for (int i = 0; i < 7; i++) r.d[i] = (uint8_t)(x.d[i] + i + 1);
    return r;
}

struct S8 abi_echo_s8(struct S8 x) {
    struct S8 r;
    r.a = x.a + 10;
    r.b = x.b + 20;
    return r;
}

struct S9 abi_echo_s9(struct S9 x) {
    struct S9 r;
    for (int i = 0; i < 9; i++) r.d[i] = (uint8_t)(x.d[i] + i + 1);
    return r;
}

struct S12 abi_echo_s12(struct S12 x) {
    struct S12 r;
    r.a = x.a + 100;
    r.b = x.b + 200;
    r.c = x.c + 300;
    return r;
}

struct S15 abi_echo_s15(struct S15 x) {
    struct S15 r;
    for (int i = 0; i < 15; i++) r.d[i] = (uint8_t)(x.d[i] + i + 1);
    return r;
}

struct S16 abi_echo_s16(struct S16 x) {
    struct S16 r;
    r.a = x.a + 1000;
    r.b = x.b + 2000;
    return r;
}

uint64_t abi_sum_s17(struct S17 x) {
    uint64_t s = 0;
    for (int i = 0; i < 17; i++) s += (uint64_t)x.d[i] * (uint64_t)(i + 1);
    x.d[0] = 0xEE;
    return s;
}

uint64_t abi_sum_s19(struct S19 x) {
    uint64_t s = 0;
    for (int i = 0; i < 19; i++) s += (uint64_t)x.d[i] * (uint64_t)(i + 1);
    x.d[18] = 0xDD;
    return s;
}

uint64_t abi_sum_s24(struct S24 x) {
    /* Mutate by-value parameter to verify caller's original copy is untouched! */
    x.a += 1;
    return (x.a - 1) + x.b * 3 + x.c * 7;
}

struct S24 abi_echo_s24(struct S24 x) {
    struct S24 r;
    r.a = x.a + 100;
    r.b = x.b + 200;
    r.c = x.c + 300;
    return r;
}

uint64_t abi_sum_s25(struct S25 x) {
    uint64_t s = 0;
    for (int i = 0; i < 25; i++) s += (uint64_t)x.d[i] * (uint64_t)(i + 1);
    x.d[24] = 0xCC;
    return s;
}

uint64_t abi_sum_s64(struct S64 x) {
    uint64_t s = 0;
    for (int i = 0; i < 8; i++) s += x.a[i] * (uint64_t)(i + 1);
    x.a[0] = 999999;
    return s;
}

double abi_sum_packed_unalign(struct PackedUnalign x) {
    return (double)x.c + x.d * 2.0;
}

struct PaddedPseudoHfa abi_echo_padded_hfa(struct PaddedPseudoHfa x) {
    struct PaddedPseudoHfa r;
    r.a = x.a + 1.5f;
    r.b = x.b + 2.5f;
    return r;
}

struct ZeroBfFloat abi_echo_zero_bf_float(struct ZeroBfFloat x) {
    struct ZeroBfFloat r;
    r.a = x.a + 3.0f;
    r.b = x.b + 4.0f;
    return r;
}

uint64_t abi_check_bf_pack9(struct BfPack9 x) {
    return (uint64_t)x.a + (x.b ^ 0x0102030405060708ULL);
}

uint64_t abi_reg_pressure_gpr5(int a1, int a2, int a3, int a4, int a5, struct S16 s16, int tail) {
    return (uint64_t)(a1 + a2 * 2 + a3 * 3 + a4 * 4 + a5 * 5) + s16.a * 10 + s16.b * 100 + (uint64_t)tail * 1000;
}

uint64_t abi_reg_pressure_gpr7(int a1, int a2, int a3, int a4, int a5, int a6, int a7, struct S12 s12, int tail) {
    return (uint64_t)(a1 + a2 + a3 + a4 + a5 + a6 + a7) + (uint64_t)s12.a * 10 + (uint64_t)s12.b * 100
         + (uint64_t)s12.c * 1000 + (uint64_t)tail * 10000;
}

double abi_reg_pressure_fpr6(double d0, double d1, double d2, double d3, double d4, double d5, struct HfaF4 h, double tail) {
    return d0 + d1 + d2 + d3 + d4 + d5 + (double)h.a * 10.0 + (double)h.b * 20.0
         + (double)h.c * 30.0 + (double)h.d * 40.0 + tail * 100.0;
}

struct Nested abi_echo_nested(struct Nested x) {
    struct Nested r = x;
    r.inner.a = (uint8_t)(r.inner.a + 1);
    r.inner.b = (uint8_t)(r.inner.b + 2);
    r.inner.c = (uint8_t)(r.inner.c + 3);
    r.tag = (uint8_t)(r.tag ^ 0x55);
    r.val += 77;
    return r;
}

struct MixedFI abi_echo_mixed_fi(struct MixedFI x) {
    struct MixedFI r;
    r.x = x.x + 1.5;
    r.y = x.y + 42;
    return r;
}

struct MixedIF abi_echo_mixed_if(struct MixedIF x) {
    struct MixedIF r;
    r.y = x.y + 99;
    r.x = x.x * 2.0;
    return r;
}

struct HfaF1 abi_echo_hfaf1(struct HfaF1 x) {
    struct HfaF1 r = { x.a + 1.0f };
    return r;
}

struct HfaF2 abi_echo_hfaf2(struct HfaF2 x) {
    struct HfaF2 r = { x.a + 1.0f, x.b + 2.0f };
    return r;
}

struct HfaF3 abi_echo_hfaf3(struct HfaF3 x) {
    struct HfaF3 r = { x.a + 1.0f, x.b + 2.0f, x.c + 3.0f };
    return r;
}

struct HfaF4 abi_echo_hfaf4(struct HfaF4 x) {
    struct HfaF4 r = { x.a + 1.0f, x.b + 2.0f, x.c + 3.0f, x.d + 4.0f };
    return r;
}

struct HfaF4Arr abi_echo_hfaf4_arr(struct HfaF4Arr x) {
    struct HfaF4Arr r;
    r.v[0] = x.v[0] + 10.0f;
    r.v[1] = x.v[1] + 20.0f;
    r.v[2] = x.v[2] + 30.0f;
    r.v[3] = x.v[3] + 40.0f;
    return r;
}

struct HfaF4Nested abi_echo_hfaf4_nested(struct HfaF4Nested x) {
    struct HfaF4Nested r;
    r.lo.a = x.lo.a + 1.0f;
    r.lo.b = x.lo.b + 2.0f;
    r.hi.a = x.hi.a + 3.0f;
    r.hi.b = x.hi.b + 4.0f;
    return r;
}

struct HfaD1 abi_echo_hfad1(struct HfaD1 x) {
    struct HfaD1 r = { x.a + 1.25 };
    return r;
}

struct HfaD2 abi_echo_hfad2(struct HfaD2 x) {
    struct HfaD2 r = { x.a + 1.25, x.b + 2.5 };
    return r;
}

struct HfaD3 abi_echo_hfad3(struct HfaD3 x) {
    struct HfaD3 r = { x.a + 1.25, x.b + 2.5, x.c + 3.75 };
    return r;
}

struct HfaD4 abi_echo_hfad4(struct HfaD4 x) {
    struct HfaD4 r = { x.a + 1.25, x.b + 2.5, x.c + 3.75, x.d + 5.0 };
    return r;
}

int abi_check_bf_layout(struct BfSysv s, struct BfMulti m) {
    int sz = (int)sizeof(struct BfSysv);
    int off = (int)offsetof(struct BfSysv, c);
    return sz * 100000 + off * 10000 + (int)s.b * 1000 + (int)(unsigned char)s.c
         + (int)m.a + m.b * 10 + (int)m.c + (int)(unsigned char)m.tail;
}

union U8 abi_echo_u8(union U8 x) {
    union U8 r;
    r.p.lo = (uint16_t)(x.p.lo + 3);
    r.p.hi = (uint16_t)(x.p.hi + 5);
    return r;
}

union U16 abi_echo_u16(union U16 x) {
    union U16 r;
    r.u[0] = x.u[0] ^ 0x1122334455667788ULL;
    r.u[1] = x.u[1] + 0x12345678ULL;
    return r;
}

struct S3 abi_invoke_s3(fn_s3_t fn, struct S3 x) {
    return fn(x);
}

struct S7 abi_invoke_s7(fn_s7_t fn, struct S7 x) {
    return fn(x);
}

struct S8 abi_invoke_s8(fn_s8_t fn, struct S8 x) {
    return fn(x);
}

struct S12 abi_invoke_s12(fn_s12_t fn, struct S12 x) {
    return fn(x);
}

struct HfaF4Arr abi_invoke_hfaf4_arr(fn_hfaf4_arr_t fn, struct HfaF4Arr x) {
    return fn(x);
}

#if !defined(__x86_64__) || defined(_WIN32)
uint64_t abi_invoke_s24_direct(fn_s24_sum_t fn, struct S24 x) {
    return fn(x);
}

struct S24 abi_invoke_s24_echo(fn_s24_echo_t fn, struct S24 x) {
    return fn(x);
}
#endif

struct S3 abi_load_edge_s3(const struct S3 *p) { return abi_echo_s3(*p); }
struct S5 abi_load_edge_s5(const struct S5 *p) { return abi_echo_s5(*p); }
struct S7 abi_load_edge_s7(const struct S7 *p) { return abi_echo_s7(*p); }
struct S9 abi_load_edge_s9(const struct S9 *p) { return abi_echo_s9(*p); }
struct S15 abi_load_edge_s15(const struct S15 *p) { return abi_echo_s15(*p); }
uint64_t abi_load_edge_s17(const struct S17 *p) { return abi_sum_s17(*p); }
uint64_t abi_load_edge_s19(const struct S19 *p) { return abi_sum_s19(*p); }
uint64_t abi_load_edge_s25(const struct S25 *p) { return abi_sum_s25(*p); }

_Complex float abi_echo_cf(_Complex float x, _Complex float y) {
    return (x + y) * __builtin_conjf(y);
}

_Complex double abi_echo_cd(_Complex double x, _Complex double y) {
    return x * y + __builtin_complex(1.5, -2.5);
}

struct CplxWrapF abi_echo_cplx_wrap_f(struct CplxWrapF w) {
    struct CplxWrapF r;
    r.z = w.z + __builtin_complex(0.5f, -1.5f);
    return r;
}

struct CplxWrapD2 abi_echo_cplx_wrap_d2(struct CplxWrapD2 w) {
    struct CplxWrapD2 r;
    r.a = w.a + w.b;
    r.b = w.a - w.b;
    return r;
}

double abi_reg_pressure_cplx_fpr7(double d0, double d1, double d2, double d3, double d4, double d5, double d6, _Complex double z, double tail) {
    return d0 + d1 + d2 + d3 + d4 + d5 + d6 + __real__ z * 10.0 + __imag__ z * 100.0 + tail * 1000.0;
}
