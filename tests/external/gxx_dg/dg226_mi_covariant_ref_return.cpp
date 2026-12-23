// carve-dg: exec std=c++20 diff=1 expect=dg226:25,90
#include <cstdio>
struct Pad { int p = 15; virtual ~Pad() {} };
struct Iface { int k = 25; virtual ~Iface() {} virtual int score() const { return k; } };
struct Impl : Pad, Iface { int z = 50; int score() const override { return p + k + z; } };
struct Provider { virtual ~Provider() {} virtual Iface& get() = 0; };
struct ImplProvider : Provider { Impl imp; Impl& get() override { return imp; } };
int main() {
    ImplProvider ip; Provider& pr = ip;
    Iface& rf = pr.get();
    std::printf("dg226:%d,%d\n", rf.k, rf.score());
    return 0;
}
