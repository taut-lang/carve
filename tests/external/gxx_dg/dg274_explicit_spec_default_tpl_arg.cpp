// carve-dg: exec std=c++20 diff=1 expect=dg274:99,0
#include <cstdio>

struct FlagTag {};
struct OtherTag {};

template <typename T, typename Enable = void>
struct WaitTraits {
    static constexpr int ready = 0;
};

template <>
struct WaitTraits<FlagTag> {
    static constexpr int ready = 99;
};

int main() {
    std::printf("dg274:%d,%d\n", WaitTraits<FlagTag>::ready, WaitTraits<OtherTag>::ready);
    return 0;
}
