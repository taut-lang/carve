/* tests/c_conformance/61_a08_a09_soundness_controls.c
 *
 * Permanent A-08/A-09 FTDD negative controls verified across -O0, -O2, -O3, and -ffp-contract=fast:
 *   1. Strict IEEE-754 non-dyadic tiled accumulation (1.0 + 2^-27) * (1.0 - 2^-27) + (-1.0):
 *      default -O0/-O2/-O3 MUST use 2 roundings -> 0x0000000000000000 (ZERO implicit FMA contraction!),
 *      while explicit -ffp-contract=fast contracts to 1 rounding -> 0xbc90000000000000 (-2^-54).
 *   2. `__attribute__((noinline))` & conflicting `__attribute__((noinline, always_inline))` MUST NOT inline.
 *   3. Non-restrict `const int *p` aliasing mutable `int *q` MUST reload `*p` after `*q = 77`.
 *   4. `volatile char *` MUST NOT fold across `||`-of-`==`, `&&` range, or `*vp++`.
 *   5. Escaping local alloca `return callee_reads(&x)` MUST NOT lower to sibling `tailcall`.
 *   6. Static composite globals targeting `.rodata`, defined fn, `.bss`, and nonzero addend (`+2`).
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static double g_a[16];
static double g_b[16];
static double g_c[16];

static void tiled_ieee_accum(void) {
    for (int i0 = 0; i0 < 4; i0 += 4) {
        for (int j0 = 0; j0 < 4; j0 += 4) {
            for (int k0 = 0; k0 < 4; k0 += 4) {
                for (int i = i0; i < i0 + 4; ++i) {
                    double *c_row = &g_c[i * 4];
                    for (int k = k0; k < k0 + 4; ++k) {
                        double s = g_a[i * 4 + k];
                        const double *b_row = &g_b[k * 4];
                        for (int j = j0; j < j0 + 4; ++j) {
                            c_row[j] += s * b_row[j];
                        }
                    }
                }
            }
        }
    }
}

__attribute__((noinline))
static int noinline_helper(int x) {
    return x * 3 + 1;
}

__attribute__((noinline, always_inline))
static int noinline_beats_always(int x) {
    return x + 7;
}

__attribute__((always_inline))
static inline int always_inl_helper(int x) {
    return x + 5;
}

__attribute__((noinline))
static int const_alias_reload(const int *p, int *q) {
    int a = *p;
    *q = 77;
    return a + *p;
}

__attribute__((noinline))
static int vol_cond_no_fold(volatile char *vp) {
    int hit = 0;
    if (*vp == ' ' || *vp == '\t' || *vp == '\n' || *vp == '\r') hit += 1;
    if (*vp >= '0' && *vp <= '9') hit += 2;
    char ch = *vp++;
    return hit + (int)ch;
}

__attribute__((noinline))
static int callee_reads(int *p) {
    return *p + 1;
}

__attribute__((noinline))
static int caller_escapes(void) {
    int x = 41;
    return callee_reads(&x);
}

static int fn_target(int v) { return v + 100; }
static int fn_alt_a(int v) { return v + 200; }
static int fn_alt_b(int v) { return v + 300; }

static int g_bss_arr[4];
typedef struct {
    const char *label;
    const char *sliced;
    int (*fn)(int);
    int *bss_ptr;
} StaticComp;

static StaticComp g_comp = {
    "hello",
    &"abcdef"[2],
    fn_target,
    g_bss_arr
};

/* A-09 designated initializer & union reloc override controls:
 * later designators MUST evict superseded static relocations (both ptr->ptr and ptr->NULL/int)! */
typedef int (*IntFn)(int);
static const IntFn g_override_tbl[3] = {
    [0] = fn_target,
    [1] = fn_target,
    [2] = fn_target,
    [0] = fn_alt_a,
    [1] = 0,
    [2] = fn_alt_b
};
typedef union { IntFn fn; int raw; } FnOrInt;
static const FnOrInt g_union_override = { .fn = fn_target, .raw = 77 };

int main(void) {
    double eps = 1.0 / 134217728.0; /* 2^-27 */
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            g_a[i * 4 + j] = (j == 0) ? (1.0 + eps) : 0.0;
            g_b[i * 4 + j] = (i == 0) ? (1.0 - eps) : 0.0;
            g_c[i * 4 + j] = -1.0;
        }
    }
    tiled_ieee_accum();
    uint64_t bits = 0;
    memcpy(&bits, &g_c[0], 8);

    int av = 10;
    int r_alias = const_alias_reload(&av, &av);
    int r_noinl = noinline_helper(5) + noinline_beats_always(3) + always_inl_helper(4);

    volatile char vbuf[2] = { '5', 'X' };
    int r_vol = vol_cond_no_fold(vbuf);

    int r_esc = caller_escapes();

    g_bss_arr[0] = 9;
    int r_comp = (int)g_comp.label[0] + (int)g_comp.sliced[0] + g_comp.fn(23) + g_comp.bss_ptr[0];
    int r_ov = g_override_tbl[0](1) + (g_override_tbl[1] == 0 ? 10 : -999)
             + g_override_tbl[2](2) + g_union_override.raw;

    printf("a08:%016llx,%d,%d,%d,%d,%d,%d\n",
           (unsigned long long)bits, r_alias, r_noinl, r_vol, r_esc, r_comp, r_ov);
    return 0;
}
