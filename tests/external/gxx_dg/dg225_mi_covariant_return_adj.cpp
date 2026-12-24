// carve-dg: exec std=c++20 diff=1 expect=dg225:20,60,1
#include <cstdio>
struct A { int a = 10; virtual ~A() {} };
struct B { int b = 20; virtual ~B() {} virtual int id() const { return b; } };
struct D : A, B { int d = 30; int id() const override { return a + b + d; } };
struct BaseF { virtual ~BaseF() {} virtual B* make(bool ok) = 0; };
struct DerF : BaseF { D obj; D* make(bool ok) override { return ok ? &obj : nullptr; } };
int main() {
    DerF df; BaseF* bf = &df;
    B* bp = bf->make(true);
    B* np = bf->make(false);
    std::printf("dg225:%d,%d,%d\n", bp->b, bp->id(), np == nullptr ? 1 : 0);
    return 0;
}
