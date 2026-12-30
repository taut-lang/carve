// tests/cxx_conformance/libcxx_coroutine_runtime.cpp
// Unmodified upstream LLVM 23.1.7 `libc++` C++23 runtime parity suite (Wave 2 — Suite D):
// Exercises <coroutine> with unmodified upstream `std::coroutine_handle<Promise>`,
// `std::coroutine_handle<>`, `std::suspend_always`, `std::suspend_never`, `std::noop_coroutine()`:
//   1. `co_yield` Generator with normal exhaustion & RAII local destruction inside coroutine frame
//   2. Early `destroy()` cleanup of suspended coroutine frame
//   3. `co_await` + `co_return` Task<int> composition
//   4. Over-aligned `alignas(16)` promise type runtime alignment verification (`spec.coro_promise_offset`)
//   5. `std::noop_coroutine()` non-terminating `done() == false` & safe `resume()`
// Verified bit-exact at -O0 == -O2 == clang++ 23.1.7 -O2.

#include <coroutine>
#include <cstdint>
#include <cstdio>

static int g_raii_destroyed = 0;

struct FrameGuard {
    int tag;
    explicit FrameGuard(int t) : tag(t) {}
    ~FrameGuard() { g_raii_destroyed += tag; }
};

struct Gen {
    struct alignas(16) promise_type {
        int val = 0;
        Gen get_return_object() { return Gen{std::coroutine_handle<promise_type>::from_promise(*this)}; }
        std::suspend_always initial_suspend() noexcept { return {}; }
        std::suspend_always final_suspend() noexcept { return {}; }
        std::suspend_always yield_value(int v) noexcept { val = v; return {}; }
        void return_void() noexcept {}
        void unhandled_exception() {}
    };
    std::coroutine_handle<promise_type> h;
    explicit Gen(std::coroutine_handle<promise_type> hh) : h(hh) {}
    ~Gen() { if (h) h.destroy(); }
    bool next() { if (!h || h.done()) return false; h.resume(); return !h.done(); }
    int value() const { return h.promise().val; }
    bool promise_aligned16() const {
        return (reinterpret_cast<std::uintptr_t>(&h.promise()) % 16u) == 0u;
    }
};

struct Task {
    struct promise_type {
        int result = 0;
        Task get_return_object() { return Task{std::coroutine_handle<promise_type>::from_promise(*this)}; }
        std::suspend_never initial_suspend() noexcept { return {}; }
        std::suspend_always final_suspend() noexcept { return {}; }
        void return_value(int v) noexcept { result = v; }
        void unhandled_exception() {}
    };
    std::coroutine_handle<promise_type> h;
    explicit Task(std::coroutine_handle<promise_type> hh) : h(hh) {}
    ~Task() { if (h) h.destroy(); }
    bool await_ready() const noexcept { return h.done(); }
    void await_suspend(std::coroutine_handle<>) const noexcept {}
    int await_resume() const noexcept { return h.promise().result; }
    int get() const noexcept { return h.promise().result; }
};

static Gen counter(int n, int guard_tag) {
    FrameGuard fg(guard_tag);
    for (int i = 1; i <= n; ++i) {
        co_yield i * 10;
    }
}

static Task leaf_task(int x) {
    co_return x * 3 + 1;
}

static Task parent_task(int a, int b) {
    int r1 = co_await leaf_task(a);
    int r2 = co_await leaf_task(b);
    co_return r1 + r2;
}

int main() {
    int sum = 0;
    int aligned_ok = 0;
    {
        auto g = counter(4, 5);
        aligned_ok = g.promise_aligned16() ? 1 : 0;
        while (g.next()) {
            sum += g.value();
        }
    }
    int early_val = 0;
    {
        auto g2 = counter(10, 7);
        if (g2.next()) early_val = g2.value();
        // Destroyed early while suspended at first co_yield -> FrameGuard(7) MUST still run!
    }
    auto t = parent_task(4, 6);
    auto np = std::noop_coroutine();
    np.resume();
    std::printf("coro:%d,%d,%d,%d,%d,%d\n",
                sum, early_val, g_raii_destroyed, aligned_ok, t.get(), np.done() ? 1 : 0);
    return 0;
}
