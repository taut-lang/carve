// carve-dg: exec std=c++20 diff=1 expect=dg246:0,4,10,20
#include <cstdio>
template <typename T> struct Trait { static constexpr int id = 0; };
template <typename T, int N> struct Trait<T[N]> { static constexpr int id = N; };
template <typename T> struct Trait<T*> { static constexpr int id = 10; };
template <typename T> struct Trait<const T*> { static constexpr int id = 20; };
int main() {
    std::printf("dg246:%d,%d,%d,%d\n",
                Trait<int>::id, Trait<int[4]>::id, Trait<int*>::id, Trait<const int*>::id);
    return 0;
}
