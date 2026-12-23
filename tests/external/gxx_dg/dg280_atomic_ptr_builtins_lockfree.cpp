// carve-dg: exec std=c++20 diff=1 expect=dg280:1,10,10,1,99
#include <cstdio>

int main() {
    static_assert(__atomic_always_lock_free(4, nullptr));
    static_assert(__atomic_always_lock_free(8, nullptr));
    int cell = 10;
    int got = 0;
    __atomic_load(&cell, &got, __ATOMIC_ACQUIRE);
    int repl = 25;
    int prev = 0;
    __atomic_exchange(&cell, &repl, &prev, __ATOMIC_ACQ_REL);
    int exp = 25;
    int des = 99;
    bool ok = __atomic_compare_exchange(&cell, &exp, &des, false, __ATOMIC_SEQ_CST, __ATOMIC_ACQUIRE);
    int fin = 0;
    __atomic_load(&cell, &fin, __ATOMIC_RELAXED);
    std::printf("dg280:%d,%d,%d,%d,%d\n", __atomic_always_lock_free(4, nullptr) ? 1 : 0, got, prev, ok ? 1 : 0, fin);
    return 0;
}
