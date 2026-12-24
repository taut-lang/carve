// carve-dg: exec std=c++20 diff=1 expect=dg275:77
#include <cstdio>

template <typename P = void>
struct Handle;

template <>
struct Handle<void> {
    int addr;
    static constexpr Handle from_addr(int a) noexcept { return Handle{a}; }
};

struct NoopPromise {};

template <>
struct Handle<NoopPromise> {
    int id;
    constexpr operator Handle<>() const noexcept {
        return Handle<>::from_addr(id);
    }
};

int main() {
    Handle<NoopPromise> nh{77};
    Handle<> h = nh;
    std::printf("dg275:%d\n", h.addr);
    return 0;
}
