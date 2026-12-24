#include <stdio.h>
static int add1(int x) { return x + 1; }
static int mul3(int x) { return x * 3; }
static int (*choose(int k))(int) { return k ? add1 : mul3; }
int main(void) {
    int (*(*fp)(int))(int) = choose;
    printf("t265:%d,%d\n", fp(1)(10), fp(0)(10));
    return 0;
}
