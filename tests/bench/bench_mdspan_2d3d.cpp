// C++23 dense 2D/3D `std::mdspan` (`dextents<size_t, 2>` / `dextents<size_t, 3>`) benchmark:
//   - 2D dynamic-extent tiled double-precision matrix multiplication (`96x96`, tile `16`)
//   - 3D dynamic-extent tensor AXPY + reduction (`32x32x32`)
#include <mdspan>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

static double g_a[96 * 96];
static double g_b[96 * 96];
static double g_c[96 * 96];
static double g_t1[32 * 32 * 32];
static double g_t2[32 * 32 * 32];
static double g_t3[32 * 32 * 32];

using Mat2D = std::mdspan<double, std::dextents<size_t, 2>>;
using Ten3D = std::mdspan<double, std::dextents<size_t, 3>>;

__attribute__((noinline))
static void mdspan_gemm_2d(Mat2D a, Mat2D b, Mat2D c) {
    size_t M = a.extent(0), K = a.extent(1), N = b.extent(1);
    for (size_t i = 0; i < M; ++i)
        for (size_t j = 0; j < N; ++j)
            c[i, j] = 0.0;
    for (size_t ii = 0; ii < M; ii += 16)
        for (size_t kk = 0; kk < K; kk += 16)
            for (size_t jj = 0; jj < N; jj += 16)
                for (size_t i = ii; i < ii + 16; ++i)
                    for (size_t k = kk; k < kk + 16; ++k) {
                        double aik = a[i, k];
                        for (size_t j = jj; j < jj + 16; ++j)
                            c[i, j] += aik * b[k, j];
                    }
}

__attribute__((noinline))
static double mdspan_3d_axpy_stencil(Ten3D x, Ten3D y, Ten3D out, double alpha) {
    size_t D0 = x.extent(0), D1 = x.extent(1), D2 = x.extent(2);
    double sum = 0.0;
    for (size_t i = 0; i < D0; ++i) {
        for (size_t j = 0; j < D1; ++j) {
            for (size_t k = 0; k < D2; ++k) {
                double v = alpha * x[i, j, k] + y[i, j, k];
                out[i, j, k] = v;
                sum += v;
            }
        }
    }
    return sum;
}

int main() {
    for (size_t i = 0; i < 96 * 96; ++i) {
        g_a[i] = (double)((int)(i % 17) - 8) * 0.25;
        g_b[i] = (double)((int)((i * 3) % 19) - 9) * 0.25;
        g_c[i] = 0.0;
    }
    for (size_t i = 0; i < 32 * 32 * 32; ++i) {
        g_t1[i] = (double)((int)(i % 13) - 6) * 0.125;
        g_t2[i] = (double)((int)((i * 5) % 11) - 5) * 0.125;
        g_t3[i] = 0.0;
    }
    Mat2D ma(g_a, 96, 96), mb(g_b, 96, 96), mc(g_c, 96, 96);
    Ten3D t1(g_t1, 32, 32, 32), t2(g_t2, 32, 32, 32), t3(g_t3, 32, 32, 32);

    double acc_g = 0.0;
    for (int it = 0; it < 20; ++it) {
        mdspan_gemm_2d(ma, mb, mc);
        acc_g += mc[it % 96, (it * 7) % 96];
        g_a[(it * 13) % (96 * 96)] += 0.25;
    }
    double acc_3d = 0.0;
    for (int it = 0; it < 100; ++it) {
        acc_3d += mdspan_3d_axpy_stencil(t1, t2, t3, 0.5);
        g_t1[(it * 17) % (32 * 32 * 32)] += 0.25;
    }
    printf("mdspan_2d3d:g=%.2f,t3=%.2f\n", acc_g, acc_3d);
    return 0;
}
