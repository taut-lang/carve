// carve-dg: exec std=c++20 diff=1 expect=dg248:7,1,30,1
#include <cstdio>
static int g_dtors = 0;
struct VBase { int v = 7; virtual ~VBase() { ++g_dtors; } };
struct Left : virtual VBase { int l = 10; };
struct Right : virtual VBase { int r = 20; virtual int rval() const { return r; } };
struct Diamond : Left, Right { int d = 30; int rval() const override { return l + r; } };
int main() {
    VBase* vb = new Diamond();
    Left* lp = dynamic_cast<Left*>(vb);
    Right* rp = dynamic_cast<Right*>(lp);
    int res_v = vb->v;
    int ok = (lp != nullptr && rp != nullptr) ? 1 : 0;
    int rv = rp ? rp->rval() : -1;
    delete vb;
    std::printf("dg248:%d,%d,%d,%d\n", res_v, ok, rv, g_dtors);
    return 0;
}
