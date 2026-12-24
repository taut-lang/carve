// carve-dg: exec std=c++20 diff=1 expect=dg270:35,18
#include <cstdio>

struct Target { int v; };
struct Source {
    int a;
    int b;
    operator Target() const { return Target{a + b}; }
};

static int pick_score(Target t) { return t.v * 5; }
static int pick_score(int raw) { return raw * 2; }

int main() {
    Source s{3, 4};
    std::printf("dg270:%d,%d\n", pick_score(s), pick_score(9));
    return 0;
}
