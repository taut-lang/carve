#include <stdio.h>

typedef struct { int key; int seq; } Pair;
typedef int (*PairCmp)(Pair, Pair);

static int cmp_pair(Pair a, Pair b) {
    if (a.key != b.key) return (a.key < b.key) ? -1 : 1;
    return (a.seq < b.seq) ? -1 : (a.seq > b.seq ? 1 : 0);
}

static void sift_down(Pair *arr, int n, int i, PairCmp cmp) {
    while (1) {
        int best = i;
        int l = 2 * i + 1, r = 2 * i + 2;
        if (l < n && cmp(arr[best], arr[l]) < 0) best = l;
        if (r < n && cmp(arr[best], arr[r]) < 0) best = r;
        if (best == i) break;
        Pair tmp = arr[i]; arr[i] = arr[best]; arr[best] = tmp;
        i = best;
    }
}

static void heapsort_pairs(Pair *arr, int n, PairCmp cmp) {
    for (int i = n / 2 - 1; i >= 0; --i) sift_down(arr, n, i, cmp);
    for (int i = n - 1; i > 0; --i) {
        Pair tmp = arr[0]; arr[0] = arr[i]; arr[i] = tmp;
        sift_down(arr, i, 0, cmp);
    }
}

int main(void) {
    Pair a[8] = { {5,1}, {2,4}, {5,0}, {9,2}, {1,7}, {2,3}, {8,5}, {1,6} };
    heapsort_pairs(a, 8, cmp_pair);
    int h = 0;
    for (int i = 0; i < 8; ++i) h = h * 31 + a[i].key * 10 + a[i].seq;
    printf("t300:%d,%d,%d\n", a[0].key, a[7].key, h);
    return 0;
}
