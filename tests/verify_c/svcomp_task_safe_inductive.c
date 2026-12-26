// SV-COMP 2027 standalone task (Positive TRUE):
// Combines __VERIFIER_nondet_int, __VERIFIER_assume, sound inductive loop invariant
// (symbolic n up to 10000, beyond bounded unroll limit), guarded local array pointer,
// and bounded malloc/free heap safety. Expected verdict: TRUE.

extern void reach_error(void);
extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_assume(int cond);
extern void __VERIFIER_loop_invariant(int inv);
extern void *malloc(unsigned long sz);
extern void free(void *p);

int main(void) {
    int n = __VERIFIER_nondet_int();
    __VERIFIER_assume(n >= 0 && n <= 10000);

    int acc = 0;
    for (int i = 0; i < n; i++) {
        __VERIFIER_loop_invariant(i >= 0 && i <= n && acc == i);
        acc += 1;
    }
    if (acc != n) {
        reach_error();
    }

    int arr[4] = { 10, 20, 30, 40 };
    int idx = __VERIFIER_nondet_int();
    __VERIFIER_assume(idx >= 0 && idx < 4);
    int flag = __VERIFIER_nondet_int();
    int *p = flag ? arr : (int *)0;
    int pick = 0;
    if (p != (int *)0) {
        pick = *(p + idx);
    }
    if (pick < 0 || pick > 40) {
        reach_error();
    }

    int *hp = (int *)malloc(4 * sizeof(int));
    if (hp != (int *)0) {
        hp[0] = 7;
        hp[3] = 35;
        int total = hp[0] + hp[3];
        if (total != 42) {
            reach_error();
        }
        free(hp);
    }
    return 0;
}
