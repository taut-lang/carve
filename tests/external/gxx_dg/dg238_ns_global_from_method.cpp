// carve-dg: exec std=c++20 diff=1 expect=dg238:3,30
#include <cstdio>
namespace eng {
static int g_hits = 0;
static int g_sum = 0;
struct Worker {
    int w;
    Worker(int x) : w(x) { ++g_hits; g_sum += w; }
    void bump(int d) { ++g_hits; g_sum += d; }
};
}
int main() {
    eng::Worker a(10), b(15);
    a.bump(5);
    std::printf("dg238:%d,%d\n", eng::g_hits, eng::g_sum);
    return 0;
}
