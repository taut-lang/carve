// carve-dg: exec std=c++26 diff=0 expect=dg259:25
#include <cstdio>
int safe_mul_add(int a, int b)
    pre(a >= 0 && b >= 0)
    post(r: r >= a)
{
    contract_assert(a + b >= 0);
    return a * b + a;
}
int main() {
    std::printf("dg259:%d\n", safe_mul_add(5, 4));
    return 0;
}
