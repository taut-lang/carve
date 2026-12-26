// Unmodified upstream LLVM 23.1.7 libc++ runtime parity test: IEEE-754 STL algorithm & numeric pipeline
// Exercises `<algorithm>`, `<numeric>`, `<vector>`, `<cmath>`, `<cstdint>`, `<cstring>` verifying
// strict 64-bit IEEE-754 bit-exact hex parity (`-O0` == `-O2` == host `clang++ -O2`) per A-08.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <numeric>
#include <vector>

static uint64_t fbits(double x) {
    uint64_t u = 0;
    std::memcpy(&u, &x, sizeof(u));
    return u;
}

int main() {
    std::vector<double> xs = { 0.1, 0.2, 0.3, -1.5, 2.25, 1e-12, 3.141592653589793 };
    std::vector<double> ys = { 1.5, -0.75, 0.25, 2.0, 0.5, 1e12, 0.125 };
    double dot = std::inner_product(xs.begin(), xs.end(), ys.begin(), 0.0);
    std::vector<double> ps(xs.size());
    std::partial_sum(xs.begin(), xs.end(), ps.begin());
    std::sort(xs.begin(), xs.end());
    double s0 = std::accumulate(xs.begin(), xs.end(), 0.0);
    double fm = std::fma(0.1, 0.2, 0.3);
    std::printf("fp:%016llx,%016llx,%016llx,%016llx,%016llx\n",
                (unsigned long long)fbits(dot),
                (unsigned long long)fbits(ps.back()),
                (unsigned long long)fbits(s0),
                (unsigned long long)fbits(xs.front()),
                (unsigned long long)fbits(fm));
    return 0;
}
