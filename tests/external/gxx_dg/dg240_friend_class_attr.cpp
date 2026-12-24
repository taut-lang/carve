// carve-dg: exec std=c++20 diff=1 expect=dg240:84
#include <cstdio>
class Helper;
class Secret {
    int v;
public:
    Secret(int x) : v(x) {}
    friend class __attribute__((visibility("default"))) Helper;
};
class Helper {
public:
    static int reveal(const Secret& s) { return s.v * 2; }
};
int main() {
    Secret s(42);
    std::printf("dg240:%d\n", Helper::reveal(s));
    return 0;
}
