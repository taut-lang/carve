// Unmodified upstream LLVM 23.1.7 libc++ runtime parity test: tuple, random, mutex & unique_ptr
// Exercises `<tuple>` (`std::make_tuple`, `std::apply`, `std::forward_as_tuple`), `<utility>`
// (`std::piecewise_construct`), `<random>` (`std::mt19937`, `std::uniform_int_distribution`),
// `<mutex>` (`std::mutex`, `std::lock_guard`), and `<memory>` (`std::make_unique<T>`, `unique_ptr<int[]>`),
// natively under `-stdlib=libc++ -std=c++20` at BOTH `-O0` and `-O2` (bit-exact vs `clang++ -O2`).
#include <cstdint>
#include <cstdio>
#include <memory>
#include <mutex>
#include <random>
#include <tuple>
#include <utility>

struct Box {
    int v;
    explicit Box(int x) : v(x) {}
};

int main() {
    auto t = std::make_tuple(10, 20, 30);
    int s = std::apply([](int a, int b, int c) { return a + b * 10 + c * 100; }, t);
    std::pair<const int, int> pw(std::piecewise_construct, std::forward_as_tuple(42), std::forward_as_tuple(7));

    std::mt19937 rng(12345);
    std::uniform_int_distribution<int> dist(1, 100);
    uint32_t r0 = rng();
    int r1 = dist(rng);

    std::mutex mtx;
    int guarded = 0;
    {
        std::lock_guard<std::mutex> lk(mtx);
        guarded = 99;
    }

    auto up = std::make_unique<Box>(55);
    auto arr = std::make_unique<int[]>(4);
    arr[2] = 77;

    std::printf("trm:%d,%d,%d,%u,%d,%d,%d,%d\n", s, pw.first, pw.second, r0, r1, guarded, up->v, arr[2]);
    return 0;
}
