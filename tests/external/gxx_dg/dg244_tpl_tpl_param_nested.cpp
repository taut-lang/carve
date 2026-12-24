// carve-dg: exec std=c++20 diff=1 expect=dg244:42,84
#include <cstdio>
template <typename T> struct Cell { T v; T doubled() const { return v + v; } };
template <template <typename> class Container, typename T>
struct Holder {
    Container<T> item;
    T get() const { return item.v; }
    T dbl() const { return item.doubled(); }
};
int main() {
    Holder<Cell, int> h{{42}};
    std::printf("dg244:%d,%d\n", h.get(), h.dbl());
    return 0;
}
