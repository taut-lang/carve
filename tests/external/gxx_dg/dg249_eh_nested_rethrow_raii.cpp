// carve-dg: exec-unix std=c++20 diff=1 expect=dg249:99,0,4
#include <cstdio>
static int g_live = 0, g_tot = 0;
struct Scoped { Scoped() { ++g_live; ++g_tot; } ~Scoped() { --g_live; } };
struct Err { int code; Err(int c) : code(c) {} };
static void level2() { Scoped s2; throw Err(99); }
static void level1() {
    Scoped s1;
    try { level2(); } catch (const Err& e) { Scoped s3; if (e.code == 99) throw; }
}
int main() {
    int code = 0;
    {
        Scoped s0;
        try { level1(); } catch (const Err& e) { code = e.code; }
    }
    std::printf("dg249:%d,%d,%d\n", code, g_live, g_tot);
    return 0;
}
