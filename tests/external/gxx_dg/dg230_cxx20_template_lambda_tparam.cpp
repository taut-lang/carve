// carve-dg: exec std=c++20 diff=1 expect=dg230:7,40,300
#include <cstdio>
int main() {
    auto add = []<typename T>(T a, T b) { return a + b; };
    int i = add(3, 4);
    int d = (int)(add(1.5, 2.5) * 10.0);
    long long l = add(100LL, 200LL);
    std::printf("dg230:%d,%d,%lld\n", i, d, l);
    return 0;
}
