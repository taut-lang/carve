// carve-dg: exec std=c++20 diff=1 expect=dg235:42,99
#include <cstdio>
template <typename T>
struct BaseBox {
    T val;
    bool engaged;
    BaseBox() : val(0), engaged(false) {}
    BaseBox(int tag, T v) : val(v + tag), engaged(true) {}
};
template <typename T>
struct Wrapper : BaseBox<T> {
    using __base = BaseBox<T>;
    Wrapper(T v) : __base(2, v) {}
};
int main() {
    Wrapper<int> a(40);
    Wrapper<int> b(97);
    std::printf("dg235:%d,%d\n", a.engaged ? a.val : -1, b.engaged ? b.val : -1);
    return 0;
}
