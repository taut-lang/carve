#include <stdio.h>
static void bit_add(int *bit, int n, int idx, int delta) {
    for (; idx <= n; idx += idx & -idx) bit[idx] += delta;
}
static int bit_sum(const int *bit, int idx) {
    int s = 0;
    for (; idx > 0; idx -= idx & -idx) s += bit[idx];
    return s;
}
int main(void) {
    int bit[17] = {0};
    for (int i = 1; i <= 16; ++i) bit_add(bit, 16, i, i * 3);
    bit_add(bit, 16, 5, 100);
    bit_add(bit, 16, 12, -20);
    int r1 = bit_sum(bit, 10) - bit_sum(bit, 3);
    int r2 = bit_sum(bit, 16);
    printf("t290:%d,%d\n", r1, r2);
    return 0;
}
