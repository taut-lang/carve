// carve-dg: exec std=c++20 diff=1 expect=dg250:16,17
#include <cstdio>
static int run_cb(int (*f)(int), int v) { return f(v); }
int main() {
    int (*fp)(int) = [](int x) { return x * 3 + 1; };
    std::printf("dg250:%d,%d\n", fp(5), run_cb([](int x) { return x + 7; }, 10));
    return 0;
}
