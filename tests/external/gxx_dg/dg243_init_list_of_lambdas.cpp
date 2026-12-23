// carve-dg: exec std=c++20 diff=1 expect=dg243:15,30
#include <cstdio>
using Fn = int(*)(int);
int main() {
    Fn ops[2] = {
        [](int x) { return x + 5; },
        [](int x) { return x * 3; }
    };
    std::printf("dg243:%d,%d\n", ops[0](10), ops[1](10));
    return 0;
}
