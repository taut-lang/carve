// carve-dg: exec std=c++20 diff=1 expect=dg227:771,0
#include <cstdio>
#include <new>
static int g_live = 0;
struct Live {
    int x;
    Live(int v) : x(v) { ++g_live; }
    ~Live() { --g_live; }
};
struct Storage {
    union { int i; Live l; };
    bool is_l;
    Storage(int v) : i(v), is_l(false) {}
    void set_live(int v) {
        if (is_l) l.~Live();
        new (&l) Live(v);
        is_l = true;
    }
    ~Storage() { if (is_l) l.~Live(); }
};
int main() {
    int mid = 0;
    { Storage s(5); s.set_live(77); mid = s.l.x * 10 + g_live; }
    std::printf("dg227:%d,%d\n", mid, g_live);
    return 0;
}
