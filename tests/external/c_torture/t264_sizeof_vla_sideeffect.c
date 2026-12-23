#include <stdio.h>
static int side = 0;
static int bump(int n) { side += 1; return n + 2; }
int main(void) {
    int a = 0;
    size_t s1 = sizeof(a++);
    size_t s2 = sizeof(int[bump(3)]);
    printf("t264:%zu,%zu,%d,%d\n", s1, s2, a, side);
    return 0;
}
