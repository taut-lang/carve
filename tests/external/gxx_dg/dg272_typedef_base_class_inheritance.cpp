// carve-dg: exec std=c++20 diff=1 expect=dg272:17,4
#include <cstdio>

template <typename T>
struct BufBase {
    typedef T value_type;
    value_type data;
    value_type get() const { return data; }
};

typedef BufBase<int> IntBuf;

struct DerivedBuf : public IntBuf {
    value_type doubled() const { return get() * 2 + 1; }
};

int main() {
    DerivedBuf d;
    d.data = 8;
    std::printf("dg272:%d,%zu\n", d.doubled(), sizeof(DerivedBuf::value_type));
    return 0;
}
