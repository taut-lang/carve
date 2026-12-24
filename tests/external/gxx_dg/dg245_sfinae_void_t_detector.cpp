// carve-dg: exec std=c++20 diff=1 expect=dg245:1,0
#include <cstdio>
template <typename...> using my_void_t = void;
template <typename T, typename = void> struct has_tag { static constexpr int value = 0; };
template <typename T> struct has_tag<T, my_void_t<typename T::tag_type>> { static constexpr int value = 1; };
struct WithTag { using tag_type = int; };
struct NoTag { int x; };
int main() {
    std::printf("dg245:%d,%d\n", has_tag<WithTag>::value, has_tag<NoTag>::value);
    return 0;
}
