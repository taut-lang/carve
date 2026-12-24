// carve-dg: exec std=c++20 diff=1 expect=dg282:33
#include <cstdio>

template <typename T>
struct Ops {
    static void bump(T& obj, int delta) { obj.v += delta; }
};

struct Counter {
    int v;
    void add_twice(int d) {
        Ops<Counter>::bump(*this, d);
        Ops<Counter>::bump(*this, d * 2);
    }
};

int main() {
    Counter c{3};
    c.add_twice(10);
    std::printf("dg282:%d\n", c.v);
    return 0;
}
