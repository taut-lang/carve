// carve-dg: exec-unix std=c++20 diff=1 expect=dg229:1,77
#include <cstdio>
static int g_dtor = 0;
struct Guarded {
    int v;
    Guarded(int x) : v(x) {}
    Guarded() : Guarded(77) { throw v; }
    ~Guarded() { ++g_dtor; }
};
int main() {
    int caught = 0;
    try { Guarded g; (void)g; } catch (int e) { caught = e; }
    std::printf("dg229:%d,%d\n", g_dtor, caught);
    return 0;
}
