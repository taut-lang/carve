#include <stdio.h>
static int f0(int x) { return x + 1; }
static int f1(int x) { return x * 3; }
static int f2(int x) { return x - 5; }
static int (*const ops[3])(int) = { [2] = f2, [0] = f0, [1] = f1 };
int main(void) {
    int v = 10;
    for (int i = 0; i < 3; ++i) v = ops[i](v);
    printf("t266:%d\n", v);
    return 0;
}
