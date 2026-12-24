#include <stdio.h>
#define CALL_WITH_BASE(fn, ...) fn(10 __VA_OPT__(,) __VA_ARGS__)
static int f1(int a) { return a * 2; }
static int f3(int a, int b, int c) { return a + b * 2 + c * 3; }
int main(void) {
    printf("t286:%d,%d\n", CALL_WITH_BASE(f1), CALL_WITH_BASE(f3, 5, 7));
    return 0;
}
