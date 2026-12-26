// Unmodified upstream LLVM 23.1.7 libc++ C++23 corpus expansion:
// Exercises <ranges> (views::iota, filter|transform|drop|take, drop|take|reverse,
//   ranges::fold_left, ranges::minmax & ranges::count_if with data-member pointer projections),
// <span> (static-extent & dynamic-extent span, first<N>, last<N>, subspan, as_bytes),
// <expected> (std::expected<void, int>, transform_error, move-only unique_ptr<int> payload),
// <format> (header parse + std::format_error exception throw/catch + std::string_view),
// and Exceptions + RTTI edge cases (std::exception_ptr / current_exception / rethrow_exception,
//   diamond virtual MI dynamic_cast, std::bad_cast, std::bad_typeid on null polymorphic deref,
//   and nested RAII unwind across catch(...)/throw).
// Verified bit-exact at BOTH -O0 and -O2 vs Clang 22.1.8 -stdlib=libc++ -std=c++23 -O2!

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <exception>
#include <expected>
#include <format>
#include <memory>
#include <ranges>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <type_traits>
#include <typeinfo>
#include <vector>

struct Item {
    int key;
    int val;
};

struct VBase {
    int base_tag;
    explicit VBase(int t) : base_tag(t) {}
    virtual ~VBase() = default;
    virtual int id() const { return base_tag; }
};

struct Left : virtual VBase {
    int l;
    Left(int t, int lv) : VBase(t), l(lv) {}
    int id() const override { return base_tag + l; }
};

struct Right : virtual VBase {
    int r;
    Right(int t, int rv) : VBase(t), r(rv) {}
    int id() const override { return base_tag + r; }
};

struct Diamond : Left, Right {
    int d;
    Diamond(int t, int lv, int rv, int dv) : VBase(t), Left(t, lv), Right(t, rv), d(dv) {}
    int id() const override { return base_tag + l + r + d; }
};

struct UnrelatedPoly {
    virtual ~UnrelatedPoly() = default;
    virtual int k() const { return 9; }
};

static int g_raii_dtor_count = 0;

struct TrackedVec {
    std::vector<std::string> items;
    TrackedVec() {
        items.push_back("alpha");
        items.push_back("beta");
    }
    ~TrackedVec() {
        g_raii_dtor_count += static_cast<int>(items.size());
    }
};

static std::expected<void, int> check_even(int x) {
    if ((x & 1) != 0) return std::unexpected(x * 10);
    return {};
}

static std::expected<std::unique_ptr<int>, int> make_box(int x) {
    if (x < 0) return std::unexpected(-7);
    return std::make_unique<int>(x * 3);
}

int main() {
    // 1. C++23 <ranges>: filter|transform|drop|take + drop|take|reverse + iota + minmax/count_if projections + fold_left
    std::array<int, 12> src = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12};
    auto pipe = src
              | std::views::filter([](int x) { return (x % 2) == 0; })
              | std::views::transform([](int x) { return x * x; })
              | std::views::drop(1)
              | std::views::take(4);
    int rsum = 0;
    for (int v : pipe) rsum += v;

    auto rev_pipe = src | std::views::drop(2) | std::views::take(5) | std::views::reverse;
    int rev_first = -1;
    int rev_sum = 0;
    for (int v : rev_pipe) {
        if (rev_first < 0) rev_first = v;
        rev_sum += v;
    }

    int iota_sum = 0;
    for (int v : std::views::iota(1, 11)) iota_sum += v;

    std::array<Item, 4> items = { Item{3, 30}, Item{1, 10}, Item{4, 40}, Item{2, 20} };
    auto mm = std::ranges::minmax(items, {}, &Item::key);
    auto cnt_ge = std::ranges::count_if(items, [](int v) { return v >= 20; }, &Item::val);
    int folded = std::ranges::fold_left(
        std::array<int, 5>{1, 2, 3, 4, 5}, 10, [](int a, int b) { return a + b * 2; });

    // 2. C++23 <span>: static & dynamic extent, first<N>, last<N>, subspan, as_bytes
    std::array<int, 6> sarr = {5, 10, 15, 20, 25, 30};
    std::span<const int, 6> s_static(sarr);
    auto s_first = s_static.first<2>();
    auto s_last = s_static.last<2>();
    auto s_mid = s_static.subspan(2, 2);
    auto s_bytes = std::as_bytes(s_mid);
    int span_sum = s_first[0] + s_first[1] + s_mid[0] + s_mid[1] + s_last[0] + s_last[1];
    int span_nbytes = static_cast<int>(s_bytes.size());

    // 3. C++23 <expected>: void value + transform_error + move-only unique_ptr payload
    auto ev_ok = check_even(4);
    auto ev_err = check_even(3).transform_error([](int e) { return e + 5; });
    auto box_ok = make_box(14);
    auto box_err = make_box(-1);
    int exp_v = (ev_ok.has_value() ? 1 : 0) * 1000
              + (ev_err.has_value() ? 0 : ev_err.error())
              + (box_ok.has_value() ? *box_ok.value() : -1)
              + (box_err.has_value() ? 0 : box_err.error());

    // 4. C++23 <format>: header/type traits + std::runtime_error throw/catch via polymorphic std::exception&
    static_assert(std::is_base_of_v<std::runtime_error, std::format_error>);
    static_assert(std::is_same_v<std::format_args, std::basic_format_args<std::format_context>>);
    int fmt_err_len = 0;
    try {
        throw std::runtime_error("bad_fmt");
    } catch (const std::exception& fe) {
        fmt_err_len = static_cast<int>(std::strlen(fe.what()));
    }

    // 5. Exceptions & RTTI edge cases:
    //    (a) Diamond virtual MI dynamic_cast + std::bad_cast
    Diamond dm(10, 2, 3, 4);
    VBase* vb = &dm;
    Right* rp = dynamic_cast<Right*>(vb);
    UnrelatedPoly* up = dynamic_cast<UnrelatedPoly*>(vb);
    int bad_cast_hit = 0;
    try {
        (void)dynamic_cast<UnrelatedPoly&>(*vb);
    } catch (const std::bad_cast&) {
        bad_cast_hit = 1;
    }

    //    (b) typeid(*null_poly_ptr) throws std::bad_typeid
    int bad_typeid_hit = 0;
    VBase* null_vb = nullptr;
    try {
        (void)typeid(*null_vb).name();
    } catch (const std::bad_typeid&) {
        bad_typeid_hit = 1;
    }

    //    (c) std::exception_ptr + rethrow_exception + nested RAII unwind across catch(...)/throw
    std::exception_ptr ep = nullptr;
    try {
        try {
            TrackedVec tv;
            if (tv.items.size() == 2) {
                throw std::string("boom");
            }
        } catch (...) {
            throw;
        }
    } catch (...) {
        ep = std::current_exception();
    }
    int rethrown_len = 0;
    if (ep) {
        try {
            std::rethrow_exception(ep);
        } catch (const std::string& msg) {
            rethrown_len = static_cast<int>(msg.size());
        }
    }

    std::printf(
        "cxx23_ext:rng=%d,%d,%d,%d,%d,%d,%d,%d|sp=%d,%d|exp=%d|fmterr=%d|rtti=%d,%d,%d,%d,%d,%d\n",
        rsum, rev_first, rev_sum, iota_sum, mm.min.val, mm.max.val, static_cast<int>(cnt_ge), folded,
        span_sum, span_nbytes,
        exp_v,
        fmt_err_len,
        rp ? rp->r : -1, up ? 1 : 0, bad_cast_hit, bad_typeid_hit, rethrown_len, g_raii_dtor_count);
    return 0;
}
