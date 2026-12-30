// tests/verify_c/svcomp_failclosed_suite.c — SV-COMP 2027 Fail-Closed Negative Controls (6 tasks: ALL MUST return UNKNOWN!)

extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_assume(int cond);
extern void *malloc(unsigned long sz);
extern void free(void *p);
extern int ext_unmodeled_fn(int x);

// 1. UNKNOWN: do-while loop exceeds MAX_LOOP_UNROLL (16) -> MUST fail closed as UNKNOWN
int unk_dowhile_unbounded(void) {
    int n = __VERIFIER_nondet_int();
    __VERIFIER_assume(n >= 1 && n <= 100);
    int i = 0;
    do {
        i++;
    } while (i < n);
    return i;
}

// 2. UNKNOWN: relational pointer comparison across distinct stack allocations -> MUST fail closed
int unk_ptr_cmp_distinct_bases(void) {
    int a[2] = { 1, 2 };
    int b[2] = { 3, 4 };
    int *pa = a;
    int *pb = b;
    return pa < pb ? 1 : 0;
}

// 3. UNKNOWN: pointer subtraction across distinct stack allocations -> MUST fail closed
int unk_ptr_diff_distinct_bases(void) {
    int a[2] = { 1, 2 };
    int b[2] = { 3, 4 };
    int *pa = a;
    int *pb = b;
    return (int)(pa - pb);
}

// 4. UNKNOWN: unbounded symbolic malloc size exceeds bounded heap limit -> MUST fail closed
int unk_sym_malloc_unbounded(void) {
    int n = __VERIFIER_nondet_int();
    __VERIFIER_assume(n >= 1 && n <= 10000);
    int *p = (int *)malloc((unsigned long)n * sizeof(int));
    if (p != (int *)0) {
        free(p);
    }
    return 0;
}

// 5. UNKNOWN: call to unmodeled external function -> MUST fail closed
int unk_unmodeled_extern_call(void) {
    int x = __VERIFIER_nondet_int();
    return ext_unmodeled_fn(x);
}

// 6. UNKNOWN: floating-point arithmetic outside QF_BV/QF_ABV -> MUST fail closed
int unk_float_arithmetic(void) {
    int x = __VERIFIER_nondet_int();
    double d = (double)x + 0.5;
    return d > 1.0 ? 1 : 0;
}
