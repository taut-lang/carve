// carve-dg: exec std=c++20 diff=1 expect=dg273:1,3
#include <cstdio>

struct StopState {
    static constexpr unsigned kReqBit = 1u;
    static constexpr unsigned kShift = 2u;
    int run(unsigned st) const {
        auto pred = [](unsigned s) {
            return ((s & kReqBit) != 0u) ? 1 : static_cast<int>(s >> kShift);
        };
        return pred(st);
    }
};

int main() {
    StopState ss;
    std::printf("dg273:%d,%d\n", ss.run(5u), ss.run(12u));
    return 0;
}
