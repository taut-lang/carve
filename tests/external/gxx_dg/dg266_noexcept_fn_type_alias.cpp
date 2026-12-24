// carve-dg: exec std=c++20 diff=1 expect=dg266:49,1
#include <cstdio>

using HookFn = int(int) noexcept;
static int sq_plus_one(int x) noexcept { return x * x + 1; }

template <typename F>
struct IsNoexceptFn { static constexpr int val = 0; };
template <typename R, typename A>
struct IsNoexceptFn<R(A) noexcept> { static constexpr int val = 1; };

int main() {
    HookFn *fp = &sq_plus_one;
    std::printf("dg266:%d,%d\n", fp(7) - 1, IsNoexceptFn<HookFn>::val);
    return 0;
}
