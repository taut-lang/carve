// carve-dg: exec std=c++23 diff=1 expect=dg283:64
#include <cstdio>

struct Acc {
    int v;
    Acc& add(this Acc& self, int d) {
        self.v += d;
        return self;
    }
    Acc& mul(this Acc& self, int k) {
        self.v *= k;
        return self;
    }
    int get(this const Acc& self) {
        return self.v;
    }
};

int main() {
    Acc a{5};
    a.add(3).mul(4).mul(2);
    std::printf("dg283:%d\n", a.get());
    return 0;
}
