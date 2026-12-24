#include <stdio.h>
#include <stdatomic.h>

typedef struct {
    _Atomic int head;
    _Atomic int tail;
    int slots[8];
} Ring;

static int ring_push(Ring *r, int v) {
    int h = atomic_load_explicit(&r->head, memory_order_relaxed);
    int nxt = (h + 1) & 7;
    if (nxt == atomic_load_explicit(&r->tail, memory_order_acquire)) return 0;
    r->slots[h] = v;
    atomic_store_explicit(&r->head, nxt, memory_order_release);
    return 1;
}

static int ring_pop(Ring *r, int *out) {
    int t = atomic_load_explicit(&r->tail, memory_order_relaxed);
    if (t == atomic_load_explicit(&r->head, memory_order_acquire)) return 0;
    *out = r->slots[t];
    atomic_store_explicit(&r->tail, (t + 1) & 7, memory_order_release);
    return 1;
}

int main(void) {
    Ring r = { .head = 0, .tail = 0 };
    int sum = 0, v = 0;
    for (int round = 0; round < 5; ++round) {
        for (int i = 1; i <= 5; ++i) ring_push(&r, round * 10 + i);
        while (ring_pop(&r, &v)) sum += v;
    }
    _Atomic int cas_v = 10;
    int exp = 10;
    int ok = atomic_compare_exchange_strong(&cas_v, &exp, 77);
    printf("t303:%d,%d,%d\n", sum, ok, atomic_load(&cas_v));
    return 0;
}
