// carve-dg: exec std=c++20 diff=1 expect=dg242:123
#include <cstdio>
struct BaseFacet { int base_v; BaseFacet(int b) : base_v(b) {} };
class Locale {
public:
    class Facet;
};
class Locale::Facet : public BaseFacet {
public:
    int extra;
    Facet(int b, int e) : BaseFacet(b), extra(e) {}
    int total() const { return base_v + extra; }
};
int main() {
    Locale::Facet f(100, 23);
    std::printf("dg242:%d\n", f.total());
    return 0;
}
