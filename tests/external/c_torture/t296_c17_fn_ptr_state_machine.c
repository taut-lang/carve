#include <stdio.h>

typedef struct { int state; int acc; } Machine;
typedef int (*StepFn)(Machine *, int);

static int st0(Machine *m, int x) { m->acc += x; m->state = (x & 1) ? 1 : 2; return m->acc; }
static int st1(Machine *m, int x) { m->acc ^= (x * 7); m->state = 2; return m->acc; }
static int st2(Machine *m, int x) { m->acc += x * 3; m->state = (x % 3 == 0) ? 0 : 1; return m->acc; }

int main(void) {
    StepFn tbl[3] = { st0, st1, st2 };
    Machine m = { 0, 11 };
    int trace = 0;
    for (int i = 1; i <= 15; ++i) {
        trace += tbl[m.state](&m, i * 2 + 1);
    }
    printf("t296:%d,%d,%d\n", m.state, m.acc, trace);
    return 0;
}
