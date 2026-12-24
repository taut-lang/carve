// carve-dg: exec std=c++20 diff=1 expect=dg247:15,13
#include <cstdio>
template <typename T>
struct Acc {
    T val;
    Acc(T v);
    T add(T x) const;
    template <typename U> T mix(U u) const;
};
template <typename T> Acc<T>::Acc(T v) : val(v) {}
template <typename T> T Acc<T>::add(T x) const { return val + x; }
template <typename T> template <typename U> T Acc<T>::mix(U u) const { return val + (T)u; }
int main() {
    Acc<int> a(10);
    std::printf("dg247:%d,%d\n", a.add(5), a.mix(3.75));
    return 0;
}
