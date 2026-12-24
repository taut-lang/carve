// carve-dg: exec std=c++23 diff=1 expect=dg256:55,120
#include <cstdio>
struct MathRec {
    int fib(this const MathRec& self, int n) {
        return n <= 1 ? n : self.fib(n - 1) + self.fib(n - 2);
    }
    int fact(this const MathRec& self, int n) {
        return n <= 1 ? 1 : n * self.fact(n - 1);
    }
};
int main() {
    MathRec m;
    std::printf("dg256:%d,%d\n", m.fib(10), m.fact(5));
    return 0;
}
