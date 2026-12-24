#include <stdio.h>
#include <setjmp.h>
static jmp_buf env;
static void trigger(int code) { longjmp(env, code); }
int main(void) {
    volatile int acc = 10;
    int r = setjmp(env);
    if (r == 0) {
        acc += 32;
        trigger(7);
    }
    printf("t274:%d,%d\n", r, acc);
    return 0;
}
