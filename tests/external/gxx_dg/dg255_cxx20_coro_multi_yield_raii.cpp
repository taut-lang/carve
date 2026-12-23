// carve-dg: exec std=c++20 diff=1 expect=dg255:60,1
#include <cstdio>
#include <coroutine>
static int g_coro_dtor = 0;
struct CoroGuard { ~CoroGuard() { ++g_coro_dtor; } };
struct Gen {
    struct promise_type {
        int cur = 0;
        Gen get_return_object() { return Gen{std::coroutine_handle<promise_type>::from_promise(*this)}; }
        std::suspend_always initial_suspend() noexcept { return {}; }
        std::suspend_always final_suspend() noexcept { return {}; }
        std::suspend_always yield_value(int v) noexcept { cur = v; return {}; }
        void return_void() {}
        void unhandled_exception() {}
    };
    std::coroutine_handle<promise_type> h;
    ~Gen() { if (h) h.destroy(); }
    bool next() { if (!h || h.done()) return false; h.resume(); return !h.done(); }
    int val() const { return h.promise().cur; }
};
static Gen seq() {
    CoroGuard g;
    co_yield 10;
    co_yield 20;
    co_yield 30;
}
int main() {
    int sum = 0;
    { Gen g = seq(); while (g.next()) sum += g.val(); }
    std::printf("dg255:%d,%d\n", sum, g_coro_dtor);
    return 0;
}
