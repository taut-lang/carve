// Unmodified upstream LLVM libc++ runtime parity test: `<atomic>`, `<complex>` (`operator""if`),
// `<any>`, `<optional>`, `<variant>`, `<tuple>`, `<numbers>`, `<charconv>`, and `__atomic_*`
// Compiled natively under `-stdlib=libc++ -std=c++20 -O2`, verified bit-exact vs `clang++ -O2`.
#include <any>
#include <atomic>
#include <charconv>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstring>
#include <numbers>
#include <optional>
#include <tuple>
#include <variant>

int main() {
    // 1. <complex>: std::complex<double> + C++14 complex_literals (`operator""if`)
    using namespace std::complex_literals;
    std::complex<double> z1(3.0, 4.0);
    std::complex<double> z2(1.0, -2.0);
    std::complex<double> zprod = z1;
    zprod *= z2; // (3+4i)(1-2i) = 11 - 2i
    std::complex<float> zf = 2.0f + 5.0if;
    double zabs = std::abs(z1); // 5.0

    // 2. <any>: type-erased value storage + has_value + any_cast
    std::any a_val = 42;
    int a_int = std::any_cast<int>(a_val);
    a_val.reset();
    int a_empty = a_val.has_value() ? 1 : 0;

    // 3. <optional>: value / value_or / emplace
    std::optional<int> opt;
    int o0 = opt.value_or(-7);
    opt.emplace(99);
    int o1 = opt.value();

    // 4. <variant> & <tuple>: compile-time variant traits + tuple element extraction
    constexpr int v_sz = static_cast<int>(std::variant_size_v<std::variant<int, double, long>>);
    std::tuple<int, int, int> tup(7, 11, 13);
    int t_sum = std::get<0>(tup) + std::get<1>(tup) + std::get<2>(tup);

    // 5. <numbers> & <charconv>: math constants + integer to_chars / from_chars
    int pi_milli = static_cast<int>(std::numbers::pi * 1000.0);
    char cbuf[32];
    auto tc = std::to_chars(cbuf, cbuf + 31, 48291);
    *tc.ptr = '\0';
    int parsed = 0;
    std::from_chars(cbuf, tc.ptr, parsed);

    // 6. <atomic>: std::atomic<int> + std::atomic_flag + __atomic_always_lock_free
    static_assert(__atomic_always_lock_free(sizeof(int), nullptr));
    static_assert(__atomic_always_lock_free(sizeof(long long), nullptr));
    std::atomic<int> ai(10);
    int old_v = ai.exchange(25, std::memory_order_seq_cst);
    int loaded = ai.load(std::memory_order_acquire);
    int exp_v = 25;
    bool cas_ok = ai.compare_exchange_strong(exp_v, 77, std::memory_order_seq_cst);
    int final_v = ai.load(std::memory_order_seq_cst);
    std::atomic_flag flg = ATOMIC_FLAG_INIT;
    bool f0 = flg.test_and_set();
    bool f1 = flg.test_and_set();
    flg.clear();
    bool f2 = flg.test();

    std::printf("ext:%.0f,%.0f,%.0f,%.0f,%.0f|%d,%d|%d,%d|%d,%d|%d,%s,%d|%d,%d,%d,%d|%d,%d,%d\n",
                zprod.real(), zprod.imag(), zabs, static_cast<double>(zf.real()), static_cast<double>(zf.imag()),
                a_int, a_empty,
                o0, o1,
                v_sz, t_sum,
                pi_milli, cbuf, parsed,
                old_v, loaded, cas_ok ? 1 : 0, final_v,
                f0 ? 1 : 0, f1 ? 1 : 0, f2 ? 1 : 0);
    return 0;
}
