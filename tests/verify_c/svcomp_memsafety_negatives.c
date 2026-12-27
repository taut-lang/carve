// SV-COMP 2027 multi-function verification suite:
// Tests pure-C null deref, heap OOB, double-free, guarded array decay, and invalid inductive invariant rejection.

extern void reach_error(void);
extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_assume(int cond);
extern void __VERIFIER_loop_invariant(int inv);
extern void *malloc(unsigned long sz);
extern void free(void *p);

// Negative: unguarded conditional null pointer dereference -> FALSE(valid-deref)
int bug_null_deref(int cond) {
    int arr[4] = { 1, 2, 3, 4 };
    int *p = cond ? arr : (int *)0;
    return *p;
}

// Negative: heap out-of-bounds read -> FALSE(valid-deref)
int bug_heap_oob(void) {
    int *p = (int *)malloc(4 * sizeof(int));
    if (!p) return 0;
    p[0] = 5;
    int v = p[4];
    free(p);
    return v;
}

// Negative: double free -> FALSE(valid-deref)
int bug_double_free(void) {
    int *p = (int *)malloc(2 * sizeof(int));
    if (!p) return 0;
    p[0] = 1;
    free(p);
    free(p);
    return 0;
}

// Negative: invalid (too-weak) loop invariant -> MUST fail closed as UNKNOWN (0 unsound accepts!)
int bug_weak_loop_inv(void) {
    int n = __VERIFIER_nondet_int();
    __VERIFIER_assume(n >= 0 && n <= 1000);
    int acc = 0;
    for (int i = 0; i < n; i++) {
        __VERIFIER_loop_invariant(i >= 0);
        acc += 1;
    }
    if (acc != n) reach_error();
    return acc;
}

// Negative: overflow inside loop body with invariant -> MUST catch concrete overflow (FALSE(no-overflow))!
int bug_inductive_loop_overflow(void) {
    int n = __VERIFIER_nondet_int();
    __VERIFIER_assume(n >= 0 && n <= 100000);
    int acc = 0;
    for (int i = 0; i < n; i++) {
        __VERIFIER_loop_invariant(i >= 0 && i <= n && acc >= 0);
        acc += 200000000;
    }
    return acc;
}
