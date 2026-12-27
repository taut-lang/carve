// FTDD E2E Semantic Parity & Negative-Control Suite for General-Purpose GEMM / mdspan Optimizations:
//   1. Strict IEEE-754 2-rounding bit-exactness on non-dyadic floats (detects silent FMA contraction)
//   2. NaN, +Inf, -Inf, and signed -0.0 bit-pattern preservation (`0x8000000000000000ULL`)
//   3. Runtime aliasing/overlap negative controls (`C == B`, `C == A`, partial 1-element shift overlap,
//      sub-tile row stride `stride_c < tile_b`) -> MUST fall back cleanly to scalar semantics
//   4. Edge trip counts: odd row count (`M = 17`), single row (`M = 1`), 0-trip `K = 0`, `A == B` square
//   5. 64-bit wrapping `uint64_t` outer-product blocking (`i64`) + dynamic 3D `std::mdspan` AXPY
#include <mdspan>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

using Mat2D = std::mdspan<double, std::dextents<size_t, 2>>;
using Ten3D = std::mdspan<double, std::dextents<size_t, 3>>;

static uint64_t f64_bits(double d) {
    uint64_t u = 0;
    memcpy(&u, &d, 8);
    return u;
}

static uint64_t hash_f64_arr(const double *p, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; ++i) {
        uint64_t b = f64_bits(p[i]);
        // Normalize quiet-NaN payload differences across hardware while preserving NaN vs non-NaN
        if ((b & 0x7FF0000000000000ULL) == 0x7FF0000000000000ULL && (b & 0x000FFFFFFFFFFFFFULL) != 0) {
            b = 0x7FF8000000000000ULL;
        }
        h ^= b;
        h *= 1099511628211ULL;
    }
    return h;
}

__attribute__((noinline))
static void tiled_f64_4(
    const double *a, size_t sa,
    const double *b, size_t sb,
    double *c, size_t sc,
    size_t M, size_t K, size_t N
) {
    for (size_t ii = 0; ii < M; ii += 4) {
        size_t i_end = (ii + 4 < M) ? (ii + 4) : M;
        for (size_t kk = 0; kk < K; kk += 4) {
            size_t k_end = (kk + 4 < K) ? (kk + 4) : K;
            for (size_t jj = 0; jj + 4 <= N; jj += 4) {
                for (size_t i = ii; i < i_end; ++i) {
                    double *cr = &c[i * sc];
                    for (size_t k = kk; k < k_end; ++k) {
                        double aik = a[i * sa + k];
                        const double *br = &b[k * sb];
                        for (size_t j = jj; j < jj + 4; ++j) {
                            cr[j] += aik * br[j];
                        }
                    }
                }
            }
        }
    }
}

__attribute__((noinline))
static void tiled_u64_16(
    const uint64_t *a, size_t sa,
    const uint64_t *b, size_t sb,
    uint64_t *c, size_t sc,
    size_t M, size_t K, size_t N
) {
    for (size_t ii = 0; ii < M; ii += 16) {
        size_t i_end = (ii + 16 < M) ? (ii + 16) : M;
        for (size_t kk = 0; kk < K; kk += 16) {
            size_t k_end = (kk + 16 < K) ? (kk + 16) : K;
            for (size_t jj = 0; jj + 16 <= N; jj += 16) {
                for (size_t i = ii; i < i_end; ++i) {
                    uint64_t *cr = &c[i * sc];
                    for (size_t k = kk; k < k_end; ++k) {
                        uint64_t aik = a[i * sa + k];
                        const uint64_t *br = &b[k * sb];
                        for (size_t j = jj; j < jj + 16; ++j) {
                            cr[j] += aik * br[j];
                        }
                    }
                }
            }
        }
    }
}

__attribute__((noinline))
static void mdspan_gemm_4(Mat2D a, Mat2D b, Mat2D c) {
    size_t M = a.extent(0), K = a.extent(1), N = b.extent(1);
    for (size_t ii = 0; ii < M; ii += 4) {
        size_t i_end = (ii + 4 < M) ? (ii + 4) : M;
        for (size_t kk = 0; kk < K; kk += 4) {
            size_t k_end = (kk + 4 < K) ? (kk + 4) : K;
            for (size_t jj = 0; jj + 4 <= N; jj += 4) {
                for (size_t i = ii; i < i_end; ++i) {
                    for (size_t k = kk; k < k_end; ++k) {
                        double aik = a[i, k];
                        for (size_t j = jj; j < jj + 4; ++j) {
                            c[i, j] += aik * b[k, j];
                        }
                    }
                }
            }
        }
    }
}

int main() {
    // 1. Strict IEEE-754 non-dyadic test (catches silent FMA contraction!) + odd M = 17
    double a1[17 * 8], b1[8 * 8], c1[17 * 8];
    for (size_t i = 0; i < 17 * 8; ++i) {
        a1[i] = 1.0 + (double)(i % 7 + 1) * 1e-8;
        c1[i] = -1.0 - (double)(i % 5 + 1) * 1e-8;
    }
    for (size_t i = 0; i < 8 * 8; ++i) {
        b1[i] = 1.0 - (double)(i % 9 + 1) * 1e-8;
    }
    mdspan_gemm_4(Mat2D(a1, 17, 8), Mat2D(b1, 8, 8), Mat2D(c1, 17, 8));
    uint64_t h_strict = hash_f64_arr(c1, 17 * 8);

    // 2. Signed -0.0, NaN, +Inf, -Inf preservation
    double az[4 * 4], bz[4 * 4], cz[4 * 4];
    double neg_zero = -0.0;
    double pos_inf = 1.0 / 0.0;
    double neg_inf = -1.0 / 0.0;
    double qnan = 0.0 / 0.0;
    for (size_t i = 0; i < 16; ++i) {
        az[i] = neg_zero;
        bz[i] = 0.0;
        cz[i] = neg_zero;
    }
    az[5] = pos_inf; bz[5] = 2.0;
    az[9] = neg_inf; bz[9] = 3.0;
    az[13] = qnan;   bz[13] = 1.0;
    tiled_f64_4(az, 4, bz, 4, cz, 4, 4, 4, 4);
    uint64_t negz_sign = f64_bits(cz[0]) >> 63; // -0.0 + (-0.0 * 0.0) == -0.0 (sign bit MUST stay 1!)
    uint64_t h_special = hash_f64_arr(cz, 16);

    // 3. Aliasing negative controls: C == B, C == A, partial 1-element shift, sub-tile stride
    double al_a[16], al_b[24], al_c[16];
    for (size_t i = 0; i < 16; ++i) {
        al_a[i] = 0.5 + (double)(i % 5) * 0.25;
        al_c[i] = 0.25 + (double)(i % 3) * 0.125;
    }
    for (size_t i = 0; i < 24; ++i) al_b[i] = 0.125 + (double)(i % 7) * 0.25;
    // 3a: C == B
    tiled_f64_4(al_a, 4, al_b, 4, al_b, 4, 4, 4, 4);
    uint64_t h_cb = hash_f64_arr(al_b, 16);
    // 3b: C == A
    tiled_f64_4(al_a, 4, al_c, 4, al_a, 4, 4, 4, 4);
    uint64_t h_ca = hash_f64_arr(al_a, 16);
    // 3c: Partial overlap (C = &al_b[1] overlaps B = &al_b[0])
    for (size_t i = 0; i < 24; ++i) al_b[i] = 0.5 + (double)(i % 6) * 0.25;
    tiled_f64_4(al_c, 4, al_b, 4, al_b + 1, 4, 4, 4, 4);
    uint64_t h_part = hash_f64_arr(al_b, 20);
    // 3d: Sub-tile row stride (sc = 2 < tile_b = 4 -> row i and row i+1 overlap!)
    double sub_c[16];
    for (size_t i = 0; i < 16; ++i) sub_c[i] = 0.25 * (double)i;
    tiled_f64_4(al_c, 4, al_b, 4, sub_c, 2, 4, 4, 4);
    uint64_t h_sub = hash_f64_arr(sub_c, 16);

    // 4. Edge cases: M = 1 (single row), K = 0 (0-trip), A == B (squaring fast path)
    double sq_a[16], sq_c[16];
    for (size_t i = 0; i < 16; ++i) { sq_a[i] = 0.25 * (double)(i + 1); sq_c[i] = 1.0; }
    tiled_f64_4(sq_a, 4, sq_a, 4, sq_c, 4, 4, 4, 4);   // A == B
    tiled_f64_4(sq_a, 4, sq_a, 4, sq_c, 4, 1, 4, 4);   // M == 1
    tiled_f64_4(sq_a, 4, sq_a, 4, sq_c, 4, 4, 0, 4);   // K == 0 (no-op)
    uint64_t h_edge = hash_f64_arr(sq_c, 16);

    // 5. Wrapping 64-bit `uint64_t` 2-row blocking (odd M = 17, N = 16, K = 17)
    static uint64_t ua[17 * 17], ub[17 * 16], uc[17 * 16];
    for (size_t i = 0; i < 17 * 17; ++i) ua[i] = 0x9e3779b97f4a7c15ULL * (uint64_t)(i + 1);
    for (size_t i = 0; i < 17 * 16; ++i) { ub[i] = 0xbf58476d1ce4e5b9ULL ^ (uint64_t)(i * 7); uc[i] = i; }
    tiled_u64_16(ua, 17, ub, 16, uc, 16, 17, 17, 16);
    uint64_t h_u64 = 0;
    for (size_t i = 0; i < 17 * 16; ++i) h_u64 = (h_u64 * 1315423911ULL) ^ uc[i];

    printf("parity:s=%016llx,z=%llu,sp=%016llx,cb=%016llx,ca=%016llx,pt=%016llx,sb=%016llx,ed=%016llx,u64=%016llx\n",
           (unsigned long long)h_strict, (unsigned long long)negz_sign,
           (unsigned long long)h_special, (unsigned long long)h_cb,
           (unsigned long long)h_ca, (unsigned long long)h_part,
           (unsigned long long)h_sub, (unsigned long long)h_edge,
           (unsigned long long)h_u64);
    return 0;
}
