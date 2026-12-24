// carve-dg: exec std=c++26 diff=0 expect=dg260:20,40
#include <cstdio>
template <typename... Ts>
struct Pick {
    using Second = Ts...[1];
    static Second get_last(Ts... args) { return static_cast<Second>(args...[sizeof...(Ts) - 1]); }
};
int main() {
    int a = Pick<char, int, long>::get_last(1, 10, 20L);
    int b = Pick<double, int, int, int>::get_last(1.0, 2, 3, 40);
    std::printf("dg260:%d,%d\n", a, b);
    return 0;
}
