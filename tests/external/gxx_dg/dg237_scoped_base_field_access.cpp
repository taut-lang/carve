// carve-dg: exec std=c++20 diff=1 expect=dg237:35,45
#include <cstdio>
struct NodeBase {
    int acc;
    NodeBase(int a) : acc(a) {}
};
struct NodeDer : NodeBase {
    using __base = NodeBase;
    int extra;
    NodeDer(int a, int e) : NodeBase(a), extra(e) {}
    int bump(int d) {
        __base::acc += d;
        return __base::acc + extra;
    }
};
int main() {
    NodeDer n(20, 10);
    int r1 = n.bump(5);
    int r2 = n.bump(10);
    std::printf("dg237:%d,%d\n", r1, r2);
    return 0;
}
