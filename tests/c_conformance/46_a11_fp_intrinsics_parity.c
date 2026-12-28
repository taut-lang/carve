/* tests/c_conformance/46_a11_fp_intrinsics_parity.c
 * A-11 OPT-01: Hardware IEEE-754 FP Intrinsics (`sqrt`, `fabs`, `floor`, `ceil`, `trunc`, `fma`, `fmin`, `fmax`)
 * Verifies -O0 == -O2 == Clang bit-exact parity across +0.0, -0.0, +/-Inf, qNaN, negative sqrt,
 * DEF-295 single-rounding FMA witnesses (`fmaf` 2^-24, `fma` 2^-54), and non-contraction of `a*b+c`.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint64_t d2u(double d) { uint64_t u = 0; memcpy(&u, &d, 8); return u; }
static uint32_t f2u(float f)  { uint32_t u = 0; memcpy(&u, &f, 4); return u; }
static uint64_t d2u_canon(double d) { return (d != d) ? 0x7ff8000000000000ULL : d2u(d); }
static uint32_t f2u_canon(float f)  { return (f != f) ? 0x7fc00000U : f2u(f); }
static double u2d(uint64_t u) { double d = 0.0; memcpy(&d, &u, 8); return d; }
static float  u2f(uint32_t u) { float f = 0.0f; memcpy(&f, &u, 4); return f; }

__attribute__((noinline)) double hw_sqrt(double x)  { return sqrt(x); }
__attribute__((noinline)) float  hw_sqrtf(float x)  { return sqrtf(x); }
__attribute__((noinline)) double hw_fabs(double x)  { return fabs(x); }
__attribute__((noinline)) float  hw_fabsf(float x)  { return fabsf(x); }
__attribute__((noinline)) double hw_floor(double x) { return floor(x); }
__attribute__((noinline)) float  hw_floorf(float x) { return floorf(x); }
__attribute__((noinline)) double hw_ceil(double x)  { return ceil(x); }
__attribute__((noinline)) float  hw_ceilf(float x)  { return ceilf(x); }
__attribute__((noinline)) double hw_trunc(double x) { return trunc(x); }
__attribute__((noinline)) float  hw_truncf(float x) { return truncf(x); }
__attribute__((noinline)) double hw_fma(double a, double b, double c) { return fma(a, b, c); }
__attribute__((noinline)) float  hw_fmaf(float a, float b, float c)   { return fmaf(a, b, c); }
__attribute__((noinline)) double hw_fmin(double a, double b) { return fmin(a, b); }
__attribute__((noinline)) float  hw_fminf(float a, float b)  { return fminf(a, b); }
__attribute__((noinline)) double hw_fmax(double a, double b) { return fmax(a, b); }
__attribute__((noinline)) float  hw_fmaxf(float a, float b)  { return fmaxf(a, b); }
__attribute__((noinline)) double hw_nocontract(double a, double b, double c) { return a * b + c; }
__attribute__((noinline)) double hw_sqrt_nonneg(double x) { return sqrt(x * x + fabs(x)); }

int main(void) {
    double edges_d[9] = {
        u2d(0x0000000000000000ULL), u2d(0x8000000000000000ULL),
        1.0, -1.0, 2.25, -2.75,
        u2d(0x7ff0000000000000ULL), u2d(0xfff0000000000000ULL), u2d(0x7ff8000000000000ULL)
    };
    float edges_f[9] = {
        u2f(0x00000000U), u2f(0x80000000U),
        1.0f, -1.0f, 2.25f, -2.75f,
        u2f(0x7f800000U), u2f(0xff800000U), u2f(0x7fc00000U)
    };
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < 9; i++) {
        double x = edges_d[i];
        float xf = edges_f[i];
        uint64_t vals[11] = {
            d2u_canon(hw_sqrt(x)), d2u_canon(hw_fabs(x)), d2u_canon(hw_floor(x)), d2u_canon(hw_ceil(x)), d2u_canon(hw_trunc(x)),
            (uint64_t)(__builtin_signbit(x) ? 1 : 0),
            (uint64_t)f2u_canon(hw_sqrtf(xf)), (uint64_t)f2u_canon(hw_fabsf(xf)),
            (uint64_t)f2u_canon(hw_floorf(xf)), (uint64_t)f2u_canon(hw_ceilf(xf)), (uint64_t)f2u_canon(hw_truncf(xf))
        };
        for (int j = 0; j < 11; j++) { h = (h ^ vals[j]) * 1099511628211ULL; }
    }
    /* DEF-295 single-rounding FMA witnesses */
    float af = 1.0f + u2f(0x39800000U);
    float cf = -(1.0f + u2f(0x3a000000U));
    uint32_t fmaf_bits = f2u(hw_fmaf(af, af, cf));
    double ad = 1.0 + u2d(0x3e40000000000000ULL);
    double cd = -(1.0 + u2d(0x3e50000000000000ULL));
    uint64_t fmad_bits = d2u(hw_fma(ad, ad, cd));
    uint64_t nocd_bits = d2u(hw_nocontract(ad, ad, cd));
    double qnan = edges_d[8];
    float qnanf = edges_f[8];
    int ok = (fmaf_bits == 0x33800000U)
        && (fmad_bits == 0x3c90000000000000ULL)
        && (nocd_bits == 0x0000000000000000ULL)
        && (d2u(hw_fabs(u2d(0x8000000000000000ULL))) == 0ULL)
        && (d2u(hw_fmin(qnan, 3.5)) == d2u(3.5))
        && (d2u(hw_fmin(3.5, qnan)) == d2u(3.5))
        && (d2u(hw_fmax(qnan, -2.5)) == d2u(-2.5))
        && (f2u(hw_fminf(qnanf, 3.5f)) == f2u(3.5f))
        && (f2u(hw_fmaxf(-2.5f, qnanf)) == f2u(-2.5f))
        && (d2u(hw_sqrt_nonneg(-3.0)) == d2u(sqrt(12.0)));
    printf("opt01:h=%016llx,fmaf=%08x,fmad=%016llx,noc=%016llx,ok=%d\n",
        (unsigned long long)h, (unsigned)fmaf_bits,
        (unsigned long long)fmad_bits, (unsigned long long)nocd_bits, ok);
    return ok ? 0 : 1;
}
