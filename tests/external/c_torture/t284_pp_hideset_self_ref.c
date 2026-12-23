#include <stdio.h>
static int self_val = 41;
#define self_val (self_val + 1)
static int ping(int x) { return x * 3; }
static int pong(int x) { return x + 5; }
#define ping(x) (pong(x) + 2)
#define pong(x) (ping(x) + 1)
int main(void) {
    printf("t284:%d,%d,%d\n", self_val, ping(10), pong(10));
    return 0;
}
