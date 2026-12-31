// tests/verify_c/svcomp_memsafety_suite.c — SV-COMP 2027 MemSafety Suite
// 14 tasks: 5 TRUE, 4 FALSE(valid-deref), 3 FALSE(valid-free), 2 FALSE(valid-memtrack)

extern void reach_error(void);
extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_assume(int cond);
extern void *malloc(unsigned long sz);
extern void *calloc(unsigned long n, unsigned long sz);
extern void free(void *p);

// 1. TRUE: pointer increment (p++), relational bound (p < end), and pointer diff (p - a)
int mem_true_ptr_walk_inc_cmp(void) {
    int a[4] = { 10, 20, 30, 40 };
    int *p = a;
    int *end = a + 4;
    int sum = 0;
    while (p < end) {
        sum += *p;
        p++;
    }
    if (p - a != 4 || sum != 100) {
        reach_error();
    }
    return sum;
}

// 2. TRUE: compound pointer arithmetic p += k, p -= k
int mem_true_ptr_pluseq_subeq(void) {
    int a[6] = { 1, 2, 3, 4, 5, 6 };
    int *p = a;
    p += 4;
    p -= 2;
    return *p;
}

// 3. TRUE: bounded symbolic calloc(n, sizeof(int)) with valid indexing and free
int mem_true_sym_malloc_calloc(void) {
    int n = __VERIFIER_nondet_int();
    __VERIFIER_assume(n >= 1 && n <= 8);
    int *p = (int *)calloc((unsigned long)n, sizeof(int));
    if (!p) {
        return 0;
    }
    p[0] = 11;
    p[n - 1] = 31;
    int r = p[0] + p[n - 1];
    free(p);
    return r;
}

// 4. TRUE: uninitialized pointer assigned conditionally with matching free (0 leaks)
int mem_true_conditional_alloc_free(void) {
    int c = __VERIFIER_nondet_int();
    int *p;
    int res = 0;
    if (c != 0) {
        p = (int *)malloc(2 * sizeof(int));
        if (p != (int *)0) {
            p[0] = 7;
            p[1] = 9;
            res = p[0] + p[1];
            free(p);
        }
    }
    return res;
}

// 5. TRUE: free(NULL) is a valid ISO C no-op
int mem_true_free_null_noop(void) {
    int *p = (int *)0;
    free(p);
    return 0;
}

// 6. FALSE(valid-deref): direct null pointer dereference
int mem_false_deref_null_direct(void) {
    int *p = (int *)0;
    return *p;
}

// 7. FALSE(valid-deref): dereferencing one-past-the-end after p += 3
int mem_false_deref_ptr_inc_oob(void) {
    int a[3] = { 1, 2, 3 };
    int *p = a;
    p += 3;
    return *p;
}

// 8. FALSE(valid-deref): symbolic malloc(n * sizeof(int)) out-of-bounds p[n]
int mem_false_deref_sym_malloc_oob(void) {
    int n = __VERIFIER_nondet_int();
    __VERIFIER_assume(n >= 1 && n <= 8);
    int *p = (int *)malloc((unsigned long)n * sizeof(int));
    if (!p) {
        return 0;
    }
    p[0] = 5;
    int bad = p[n];
    free(p);
    return bad;
}

// 9. FALSE(valid-deref): conditional use-after-free
int mem_false_deref_uaf_conditional(void) {
    int c = __VERIFIER_nondet_int();
    int *p = (int *)malloc(2 * sizeof(int));
    if (!p) {
        return 0;
    }
    p[0] = 42;
    if (c != 0) {
        free(p);
    }
    int v = p[0];
    if (c == 0) {
        free(p);
    }
    return v;
}

// 10. FALSE(valid-free): freeing non-base offset pointer p + 1
int mem_false_free_non_base(void) {
    int *p = (int *)malloc(4 * sizeof(int));
    if (!p) {
        return 0;
    }
    free(p + 1);
    return 0;
}

// 11. FALSE(valid-free): freeing stack array
int mem_false_free_stack_array(void) {
    int a[4] = { 1, 2, 3, 4 };
    free(a);
    return a[0];
}

// 12. FALSE(valid-free): conditional double-free
int mem_false_free_double_cond(void) {
    int c = __VERIFIER_nondet_int();
    int *p = (int *)malloc(2 * sizeof(int));
    if (!p) {
        return 0;
    }
    free(p);
    if (c != 0) {
        free(p);
    }
    return 0;
}

// 13. FALSE(valid-memtrack): direct heap memory leak at function exit
int mem_false_memtrack_direct_leak(void) {
    int *p = (int *)malloc(4 * sizeof(int));
    if (!p) {
        return 0;
    }
    p[0] = 42;
    return p[0];
}

// 14. FALSE(valid-memtrack): memory leak on early-return branch
int mem_false_memtrack_early_return(void) {
    int c = __VERIFIER_nondet_int();
    int *p = (int *)malloc(4 * sizeof(int));
    if (!p) {
        return 0;
    }
    p[0] = 1;
    if (c != 0) {
        return 1;
    }
    free(p);
    return 0;
}
