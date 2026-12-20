#ifndef CARVE_ABI_ORACLE_TYPES_H
#define CARVE_ABI_ORACLE_TYPES_H

#include <stdint.h>
#include <stddef.h>

struct S1  { uint8_t a; };
struct S2  { uint8_t a, b; };
struct S3  { uint8_t a, b, c; };
struct S5  { uint8_t d[5]; };
struct S7  { uint8_t d[7]; };
struct S8  { uint32_t a, b; };
struct S9  { uint8_t d[9]; };
struct S12 { uint32_t a, b, c; };
struct S15 { uint8_t d[15]; };
struct S16 { uint64_t a, b; };
struct S17 { uint8_t d[17]; };
struct S19 { uint8_t d[19]; };
struct S24 { uint64_t a, b, c; };
struct S25 { uint8_t d[25]; };
struct S64 { uint64_t a[8]; };

struct __attribute__((packed)) PackedUnalign {
    uint8_t c;
    double d;
};

struct PaddedPseudoHfa {
    float a;
    _Alignas(8) float b;
};

struct ZeroBfFloat {
    int : 0;
    float a;
    float b;
};

#pragma pack(push, 1)
struct BfPack9 {
    unsigned long long a : 1;
    unsigned long long b : 64;
};
#pragma pack(pop)

struct Nested {
    struct S3 inner;
    uint8_t tag;
    uint32_t val;
};

struct MixedFI {
    double x;
    int y;
};

struct MixedIF {
    int y;
    double x;
};

struct HfaF1 { float a; };
struct HfaF2 { float a, b; };
struct HfaF3 { float a, b, c; };
struct HfaF4 { float a, b, c, d; };
struct HfaF4Arr { float v[4]; };
struct HfaF4Nested { struct HfaF2 lo; struct HfaF2 hi; };

struct HfaD1 { double a; };
struct HfaD2 { double a, b; };
struct HfaD3 { double a, b, c; };
struct HfaD4 { double a, b, c, d; };

struct BfSysv {
    unsigned b : 1;
    char c;
};

struct BfMulti {
    unsigned a : 3;
    int b : 5;
    unsigned c : 9;
    char tail;
};

union U8 {
    uint32_t u;
    float f;
    struct { uint16_t lo; uint16_t hi; } p;
};

union U16 {
    double d[2];
    uint64_t u[2];
};

struct S1  abi_echo_s1(struct S1 x);
struct S2  abi_echo_s2(struct S2 x);
struct S3  abi_echo_s3(struct S3 x);
struct S5  abi_echo_s5(struct S5 x);
struct S7  abi_echo_s7(struct S7 x);
struct S8  abi_echo_s8(struct S8 x);
struct S9  abi_echo_s9(struct S9 x);
struct S12 abi_echo_s12(struct S12 x);
struct S15 abi_echo_s15(struct S15 x);
struct S16 abi_echo_s16(struct S16 x);

uint64_t abi_sum_s17(struct S17 x);
uint64_t abi_sum_s19(struct S19 x);
uint64_t abi_sum_s24(struct S24 x);
struct S24 abi_echo_s24(struct S24 x);
uint64_t abi_sum_s25(struct S25 x);
uint64_t abi_sum_s64(struct S64 x);
double abi_sum_packed_unalign(struct PackedUnalign x);
struct PaddedPseudoHfa abi_echo_padded_hfa(struct PaddedPseudoHfa x);
struct ZeroBfFloat abi_echo_zero_bf_float(struct ZeroBfFloat x);
uint64_t abi_check_bf_pack9(struct BfPack9 x);

/* Register-exhaustion rollback signatures (SysV AMD64 6-GPR/8-XMM & AAPCS64 8-GPR/8-FPR) */
uint64_t abi_reg_pressure_gpr5(int a1, int a2, int a3, int a4, int a5, struct S16 s16, int tail);
uint64_t abi_reg_pressure_gpr7(int a1, int a2, int a3, int a4, int a5, int a6, int a7, struct S12 s12, int tail);
double abi_reg_pressure_fpr6(double d0, double d1, double d2, double d3, double d4, double d5, struct HfaF4 h, double tail);

struct Nested abi_echo_nested(struct Nested x);
struct MixedFI abi_echo_mixed_fi(struct MixedFI x);
struct MixedIF abi_echo_mixed_if(struct MixedIF x);

struct HfaF1 abi_echo_hfaf1(struct HfaF1 x);
struct HfaF2 abi_echo_hfaf2(struct HfaF2 x);
struct HfaF3 abi_echo_hfaf3(struct HfaF3 x);
struct HfaF4 abi_echo_hfaf4(struct HfaF4 x);
struct HfaF4Arr abi_echo_hfaf4_arr(struct HfaF4Arr x);
struct HfaF4Nested abi_echo_hfaf4_nested(struct HfaF4Nested x);
struct HfaD1 abi_echo_hfad1(struct HfaD1 x);
struct HfaD2 abi_echo_hfad2(struct HfaD2 x);
struct HfaD3 abi_echo_hfad3(struct HfaD3 x);
struct HfaD4 abi_echo_hfad4(struct HfaD4 x);

int abi_check_bf_layout(struct BfSysv s, struct BfMulti m);
union U8 abi_echo_u8(union U8 x);
union U16 abi_echo_u16(union U16 x);

/* Indirect function-pointer callbacks (native cross-TU in abi_callee + multi-reg in Clang host) */
typedef struct S3 (*fn_s3_t)(struct S3);
typedef struct S7 (*fn_s7_t)(struct S7);
typedef struct S8 (*fn_s8_t)(struct S8);
typedef struct S12 (*fn_s12_t)(struct S12);
typedef struct HfaF4Arr (*fn_hfaf4_arr_t)(struct HfaF4Arr);
typedef uint64_t (*fn_s24_sum_t)(struct S24);
typedef struct S24 (*fn_s24_echo_t)(struct S24);

struct S3 abi_invoke_s3(fn_s3_t fn, struct S3 x);
struct S7 abi_invoke_s7(fn_s7_t fn, struct S7 x);
struct S8 abi_invoke_s8(fn_s8_t fn, struct S8 x);
struct S12 abi_invoke_s12(fn_s12_t fn, struct S12 x);
struct HfaF4Arr abi_invoke_hfaf4_arr(fn_hfaf4_arr_t fn, struct HfaF4Arr x);
#if !defined(__x86_64__) || defined(_WIN32)
uint64_t abi_invoke_s24_direct(fn_s24_sum_t fn, struct S24 x);
struct S24 abi_invoke_s24_echo(fn_s24_echo_t fn, struct S24 x);
#endif
struct S12 abi_clang_invoke_s12(fn_s12_t fn, struct S12 x);
struct HfaF4Arr abi_clang_invoke_hfaf4_arr(fn_hfaf4_arr_t fn, struct HfaF4Arr x);
uint64_t abi_clang_invoke_s24_sum(fn_s24_sum_t fn, struct S24 x);

/* Guard-page edge loaders executed inside callee TU (catches Carve intermediate copy overreads!) */
struct S3 abi_load_edge_s3(const struct S3 *p);
struct S5 abi_load_edge_s5(const struct S5 *p);
struct S7 abi_load_edge_s7(const struct S7 *p);
struct S9 abi_load_edge_s9(const struct S9 *p);
struct S15 abi_load_edge_s15(const struct S15 *p);
uint64_t abi_load_edge_s17(const struct S17 *p);
uint64_t abi_load_edge_s19(const struct S19 *p);
uint64_t abi_load_edge_s25(const struct S25 *p);

/* External Clang-compiled variadic callee */
int abi_clang_va_sum(int count, ...);
double abi_clang_va_mixed(int n, ...);

/* C99 _Complex ABI interop (AAPCS64 HFA 2xf32/2xf64, SysV AMD64 packed-XMM/2xXMM, Win64 GPR/Indirect) */
struct CplxWrapF { _Complex float z; };
struct CplxWrapD2 { _Complex double a; _Complex double b; };
_Complex float abi_echo_cf(_Complex float x, _Complex float y);
_Complex double abi_echo_cd(_Complex double x, _Complex double y);
struct CplxWrapF abi_echo_cplx_wrap_f(struct CplxWrapF w);
struct CplxWrapD2 abi_echo_cplx_wrap_d2(struct CplxWrapD2 w);
double abi_reg_pressure_cplx_fpr7(double d0, double d1, double d2, double d3, double d4, double d5, double d6, _Complex double z, double tail);

#endif
