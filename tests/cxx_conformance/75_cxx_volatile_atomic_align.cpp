// 75_cxx_volatile_atomic_align.cpp — C++20 Volatile Members/Methods/Refs, std::atomic Ordering & alignas E2E
#include <cstdio>
#include <cstdint>
#include <atomic>

struct HwDevice {
    volatile unsigned status;
    unsigned ctrl;
    unsigned read_status() const { return status + status; }
    unsigned read_ctrl_vol() volatile { return ctrl + ctrl; }
};

template<typename T>
unsigned read_twice_tpl(T *p) {
    return *p + *p;
}

extern "C" unsigned cxx_vol_member(HwDevice *d) {
    return d->status + d->status;
}

extern "C" unsigned cxx_vol_method(volatile HwDevice *d) {
    return d->read_ctrl_vol();
}

extern "C" unsigned cxx_vol_ref(volatile unsigned& r) {
    return r + r;
}

extern "C" unsigned cxx_vol_tpl(volatile unsigned *p) {
    return read_twice_tpl<volatile unsigned>(p);
}

alignas(32) int g_cxx_al32 = 123;
alignas(32) int g_cxx_bss_al32;

static int *get_cxx_static_al32() {
    alignas(32) static int s_cxx_al32 = 456;
    return &s_cxx_al32;
}

int main() {
    HwDevice dev{ 19u, 29u };
    unsigned r1 = cxx_vol_member(&dev);
    unsigned r2 = dev.read_status();
    unsigned r3 = cxx_vol_method(&dev);

    volatile unsigned v = 31u;
    unsigned r4 = cxx_vol_ref(v);
    unsigned r5 = cxx_vol_tpl(&v);
    auto& vr = v;
    unsigned r6 = vr + vr;

    std::atomic<int> atom(5);
    atom.store(12, std::memory_order_release);
    int a1 = atom.load(std::memory_order_acquire);
    int a2 = atom.fetch_add(8, std::memory_order_acq_rel);
    int exp = 20;
    bool cas_ok = atom.compare_exchange_strong(
        exp, 50, std::memory_order_acq_rel, std::memory_order_acquire);
    std::atomic_thread_fence(std::memory_order_seq_cst);
    int a3 = atom.load(std::memory_order_seq_cst);

    alignas(16) int l_cxx_al16 = 789;
    alignas(32) int l_cxx_al32 = 890;
    int *sp_cxx_al32 = get_cxx_static_al32();
    int al_ok = ((reinterpret_cast<std::uintptr_t>(&g_cxx_bss_al32) % 32u) == 0u)
             && ((reinterpret_cast<std::uintptr_t>(&g_cxx_al32) % 32u) == 0u)
             && ((reinterpret_cast<std::uintptr_t>(sp_cxx_al32) % 32u) == 0u)
             && ((reinterpret_cast<std::uintptr_t>(&l_cxx_al16) % 16u) == 0u)
             && ((reinterpret_cast<std::uintptr_t>(&l_cxx_al32) % 32u) == 0u)
             && (g_cxx_al32 == 123) && (*sp_cxx_al32 == 456)
             && (l_cxx_al16 == 789) && (l_cxx_al32 == 890);

    std::printf("cxxmem:%u,%u,%u,%u,%u,%u,%d,%d,%d,%d,%d\n",
                r1, r2, r3, r4, r5, r6, a1, a2, cas_ok ? 1 : 0, a3, al_ok);
    return (r1 == 38u && r2 == 38u && r3 == 58u && r4 == 62u && r5 == 62u && r6 == 62u
            && a1 == 12 && a2 == 12 && cas_ok && a3 == 50 && al_ok == 1) ? 0 : 1;
}
