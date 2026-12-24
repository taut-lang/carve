#include <stdio.h>
#include <setjmp.h>

static jmp_buf g_jb;

static void deep_jump(int depth, int code) {
    if (depth > 0) deep_jump(depth - 1, code + depth);
    longjmp(g_jb, code);
}

int main(void) {
    volatile int acc = 100;
    int r = setjmp(g_jb);
    if (r == 0) {
        acc += 25;
        deep_jump(4, 10);
    } else {
        acc += r;
    }
    printf("t305:%d,%d\n", r, (int)acc);
    return 0;
}
