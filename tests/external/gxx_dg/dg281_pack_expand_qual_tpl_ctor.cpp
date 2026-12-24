// carve-dg: exec std=c++20 diff=1 expect=dg281:60
#include <cstdio>

namespace fmtns {
template <typename A, typename B, typename C>
struct Tuple3 {
    A a; B b; C c;
    Tuple3(A x, B y, C z) : a(x), b(y), c(z) {}
    int sum() const { return static_cast<int>(a) + static_cast<int>(b) + static_cast<int>(c); }
};

template <typename... Args>
int make_and_sum(Args&... args) {
    return fmtns::Tuple3<Args...>(args...).sum();
}
}

int main() {
    int a = 10, b = 20, c = 30;
    std::printf("dg281:%d\n", fmtns::make_and_sum(a, b, c));
    return 0;
}
