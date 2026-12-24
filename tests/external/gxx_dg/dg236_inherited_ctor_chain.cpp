// carve-dg: exec std=c++20 diff=1 expect=dg236:1,55
#include <cstdio>
struct Root {
    int v;
    bool ok;
    Root() : v(0), ok(false) {}
    Root(int a, int b) : v(a * 10 + b), ok(true) {}
};
struct Mid : Root { using Root::Root; };
struct Leaf : Mid { using Mid::Mid; };
struct Top : Leaf {
    using __base = Leaf;
    Top(int a, int b) : __base(a, b) {}
};
int main() {
    Top t(5, 5);
    std::printf("dg236:%d,%d\n", t.ok ? 1 : 0, t.v);
    return 0;
}
