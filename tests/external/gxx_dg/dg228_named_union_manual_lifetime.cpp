// carve-dg: exec std=c++20 diff=1 expect=dg228:42,2,0
#include <cstdio>
#include <new>
static int g_c = 0, g_d = 0;
struct Box { int v; Box(int x) : v(x) { ++g_c; } ~Box() { ++g_d; } };
union Holder {
    int raw;
    Box b;
    Holder() : raw(0) {}
    ~Holder() {}
};
int main() {
    int val = 0;
    {
        Holder h;
        new (&h.b) Box(20);
        h.b.~Box();
        new (&h.b) Box(42);
        val = h.b.v;
        h.b.~Box();
    }
    std::printf("dg228:%d,%d,%d\n", val, g_c, g_c - g_d);
    return 0;
}
