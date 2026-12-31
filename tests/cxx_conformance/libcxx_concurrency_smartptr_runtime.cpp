// Upstream LLVM 23.1.7 libc++ runtime parity suite:
// Smart pointers (`shared_ptr`, `weak_ptr`, `enable_shared_from_this`, custom deleter) and
// deterministic concurrency (`thread`, `condition_variable`, `mutex`, `promise`/`future`,
// `std::async` async+deferred, `shared_mutex`).
// Verified bit-exact at BOTH -O0 and -O2 against host clang++ -O2.
#include <condition_variable>
#include <cstdio>
#include <future>
#include <memory>
#include <mutex>
#include <shared_mutex>
#include <thread>

static int g_node_dtors = 0;
static int g_custom_del = 0;

struct Node : std::enable_shared_from_this<Node> {
    int id;
    explicit Node(int i) : id(i) {}
    ~Node() { ++g_node_dtors; }
    std::shared_ptr<Node> self_ref() { return shared_from_this(); }
};

int main() {
    // 1. shared_ptr + weak_ptr + enable_shared_from_this + custom deleter
    std::weak_ptr<Node> wp;
    long uc1 = 0;
    long uc2 = 0;
    int self_id = 0;
    {
        auto sp1 = std::make_shared<Node>(42);
        wp = sp1;
        uc1 = sp1.use_count();
        auto sp2 = sp1->self_ref();
        uc2 = sp1.use_count();
        if (auto locked = wp.lock()) {
            self_id = locked->id;
        }
    }
    int expired = wp.expired() ? 1 : 0;
    {
        std::shared_ptr<int> cptr(new int(99), [](int* p) {
            g_custom_del += *p;
            delete p;
        });
    }

    // 2. Deterministic thread + condition_variable handoff
    std::mutex mtx;
    std::condition_variable cv;
    int stage = 0;
    int total = 0;
    std::thread worker([&]() {
        for (int i = 1; i <= 5; ++i) {
            std::unique_lock<std::mutex> lk(mtx);
            cv.wait(lk, [&]() { return stage == i; });
            total += i * 10;
            stage = -i;
            cv.notify_one();
        }
    });
    for (int i = 1; i <= 5; ++i) {
        std::unique_lock<std::mutex> lk(mtx);
        stage = i;
        cv.notify_one();
        cv.wait(lk, [&]() { return stage == -i; });
    }
    worker.join();

    // 3. promise/future + async (launch::async and launch::deferred)
    std::promise<int> prom;
    std::future<int> fut = prom.get_future();
    std::thread t2([p = std::move(prom)]() mutable {
        p.set_value(77);
    });
    int fv = fut.get();
    t2.join();

    auto af = std::async(std::launch::async, [](int x) { return x * 3 + 1; }, 14);
    int av = af.get();
    auto df = std::async(std::launch::deferred, [](int x) { return x * 2 + 5; }, 10);
    int dv = df.get();

    // 4. shared_mutex unique + shared locks
    std::shared_mutex smtx;
    int shared_val = 123;
    int r1 = 0;
    int r2 = 0;
    {
        std::unique_lock<std::shared_mutex> ulk(smtx);
        shared_val += 7;
    }
    {
        std::shared_lock<std::shared_mutex> sl1(smtx);
        std::shared_lock<std::shared_mutex> sl2(smtx);
        r1 = shared_val;
        r2 = shared_val * 2;
    }

    std::printf("csp:sp=%ld,%ld,%d,%d,%d,%d|conc=%d,%d,%d,%d,%d,%d\n",
                uc1, uc2, self_id, expired, g_node_dtors, g_custom_del,
                total, fv, av, dv, r1, r2);
    return 0;
}
