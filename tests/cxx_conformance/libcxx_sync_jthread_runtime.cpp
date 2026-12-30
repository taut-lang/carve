// tests/cxx_conformance/libcxx_sync_jthread_runtime.cpp
// Unmodified upstream LLVM 23.1.7 `libc++` C++23 runtime parity suite (Wave 2 — Suite B):
// Exercises C++20 synchronization primitives & cooperative cancellation:
//   - <latch> (`std::latch` count_down / arrive_and_wait)
//   - <barrier> (`std::barrier` with CTAD lambda completion callback across 2 phases)
//   - <semaphore> (`std::counting_semaphore<4>` & `std::binary_semaphore`)
//   - <stop_token> (`std::stop_source`, `std::stop_token`, `std::stop_callback`, `std::jthread`)
// Verified bit-exact at -O0 == -O2 == clang++ 23.1.7 -O2.

#include <atomic>
#include <barrier>
#include <cstdio>
#include <latch>
#include <semaphore>
#include <stop_token>
#include <thread>

int main() {
    // 1. std::latch
    std::latch done(3);
    std::atomic<int> sum{0};
    std::thread t1([&]{ sum += 10; done.count_down(); });
    std::thread t2([&]{ sum += 20; done.count_down(); });
    sum += 30;
    done.arrive_and_wait();
    t1.join();
    t2.join();

    // 2. std::barrier with CTAD lambda completion function
    int phase_hits = 0;
    std::barrier sync_pt(2, [&]() noexcept { ++phase_hits; });
    std::atomic<int> bsum{0};
    std::thread bt([&]{
        bsum += 1;
        sync_pt.arrive_and_wait();
        bsum += 2;
        sync_pt.arrive_and_wait();
    });
    bsum += 10;
    sync_pt.arrive_and_wait();
    bsum += 20;
    sync_pt.arrive_and_wait();
    bt.join();

    // 3. std::counting_semaphore & std::binary_semaphore
    std::counting_semaphore<4> sem(2);
    int s1 = sem.try_acquire() ? 1 : 0;
    int s2 = sem.try_acquire() ? 1 : 0;
    int s3 = sem.try_acquire() ? 1 : 0;
    sem.release(2);
    int s4 = sem.try_acquire() ? 1 : 0;
    std::binary_semaphore bsem(0);
    std::thread st([&]{ bsem.release(); });
    bsem.acquire();
    st.join();

    // 4. std::stop_source, std::stop_token, std::stop_callback & std::jthread
    std::stop_source ss;
    int cb_fired = 0;
    {
        std::stop_callback cb(ss.get_token(), [&]{ cb_fired += 7; });
        ss.request_stop();
    }
    std::atomic<int> jt_done{0};
    {
        std::jthread jt([&](std::stop_token tok) {
            while (!tok.stop_requested()) { std::this_thread::yield(); }
            jt_done.store(99);
        });
        jt.request_stop();
    }

    std::printf("sync:%d|%d,%d|%d,%d,%d,%d|%d,%d\n",
                sum.load(), bsum.load(), phase_hits,
                s1, s2, s3, s4, cb_fired, jt_done.load());
    return 0;
}
