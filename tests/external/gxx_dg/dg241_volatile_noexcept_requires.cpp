// carve-dg: exec std=c++20 diff=1 expect=dg241:77
#include <cstdio>
template <typename T>
struct AtomicBase {
    static constexpr bool lock_free = true;
    T val;
    void store(T v) volatile noexcept { val = v; }
};
template <typename T>
struct AtomicCell : AtomicBase<T> {
    using __base = AtomicBase<T>;
    T operator=(T d) volatile noexcept requires __base::lock_free {
        __base::store(d);
        return d;
    }
};
int main() {
    volatile AtomicCell<int> c;
    int r = (c = 77);
    std::printf("dg241:%d\n", r);
    return 0;
}
