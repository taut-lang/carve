// carve-dg: exec std=c++20 diff=1 expect=dg278:1,0
#include <cstdio>

template <typename R = double>
class UniformDist {
public:
    typedef R result_type;
    class param_type {
        result_type a_;
        result_type b_;
    public:
        param_type(result_type a = 0, result_type b = 1) : a_(a), b_(b) {}
        friend bool operator==(const param_type& x, const param_type& y) {
            return x.a_ == y.a_ && x.b_ == y.b_;
        }
    };
};

struct TagPair {
    int k;
    friend bool operator==(const TagPair& a, const TagPair& b) { return a.k == b.k; }
};

int main() {
    TagPair p1{4}, p2{4}, p3{7};
    std::printf("dg278:%d,%d\n", (p1 == p2) ? 1 : 0, (p1 == p3) ? 1 : 0);
    return 0;
}
