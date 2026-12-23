// carve-dg: exec std=c++20 diff=1 expect=dg279:42,1
#include <cstdio>

struct Guarded {
    int val;
    explicit Guarded(int v) try : val(v) {
        if (val < 0) val = -val;
    } catch (...) {
        val = 0;
    }
};

int main() {
    Guarded g(42);
    Guarded g2(-1);
    std::printf("dg279:%d,%d\n", g.val, g2.val);
    return 0;
}
