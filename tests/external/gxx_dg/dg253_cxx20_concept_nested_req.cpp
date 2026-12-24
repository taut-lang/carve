// carve-dg: exec std=c++20 diff=1 expect=dg253:14,200
#include <cstdio>
#include <concepts>
template <typename T>
concept Addable = requires(T a, T b) {
    { a + b } -> std::same_as<T>;
    requires sizeof(T) >= 4;
};
template <Addable T>
T combine(T a, T b) { return a + b; }
int main() {
    std::printf("dg253:%d,%lld\n", combine(6, 8), combine(75LL, 125LL));
    return 0;
}
