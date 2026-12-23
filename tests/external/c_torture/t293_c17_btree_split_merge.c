#include <stdio.h>
#include <stdint.h>

static uint32_t hash_mix(uint32_t x) {
    x ^= x >> 16;
    x *= 0x7feb352du;
    x ^= x >> 15;
    x *= 0x846ca68bu;
    x ^= x >> 16;
    return x;
}

typedef struct {
    int keys[64];
    int n;
} SortedBag;

static void bag_insert(SortedBag *b, int k) {
    int i = b->n;
    while (i > 0 && b->keys[i - 1] > k) {
        b->keys[i] = b->keys[i - 1];
        --i;
    }
    b->keys[i] = k;
    b->n += 1;
}

static int bag_bsearch(const SortedBag *b, int k) {
    int lo = 0, hi = b->n - 1;
    while (lo <= hi) {
        int m = lo + (hi - lo) / 2;
        if (b->keys[m] == k) return m;
        if (b->keys[m] < k) lo = m + 1;
        else hi = m - 1;
    }
    return -1;
}

int main(void) {
    SortedBag b = { .n = 0 };
    for (int i = 0; i < 48; ++i) {
        bag_insert(&b, (int)(hash_mix((uint32_t)(i + 7)) % 997u) - 400);
    }
    int ok = 1;
    for (int i = 1; i < b.n; ++i) {
        if (b.keys[i] < b.keys[i - 1]) ok = 0;
    }
    int p1 = bag_bsearch(&b, b.keys[13]);
    int p2 = bag_bsearch(&b, 9999);
    printf("t293:%d,%d,%d,%d,%d\n", b.n, ok, b.keys[0], b.keys[b.n - 1], p1 + p2);
    return 0;
}
