// carve-dg: exec std=c++20 diff=1 expect=dg252:55,120,21
#include <cstdio>
constexpr int ce_sum(int n) { return n <= 0 ? 0 : n + ce_sum(n - 1); }
constexpr int ce_fact(int n) { return n <= 1 ? 1 : n * ce_fact(n - 1); }
constexpr int ce_gcd(int a, int b) { return b == 0 ? a : ce_gcd(b, a % b); }
static_assert(ce_sum(10) == 55);
static_assert(ce_fact(5) == 120);
static_assert(ce_gcd(105, 42) == 21);
int main() {
    std::printf("dg252:%d,%d,%d\n", ce_sum(10), ce_fact(5), ce_gcd(105, 42));
    return 0;
}
