// tests/verify_c/svcomp_reach_suite.c — SV-COMP 2027 ReachSafety Suite (12 tasks: 6 TRUE, 6 FALSE(unreach-call))

extern void reach_error(void);
extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_assume(int cond);
extern void __VERIFIER_assert(int cond);
extern void __VERIFIER_loop_invariant(int inv);

// 1. TRUE: bounded abs + clamp guarantees [0, 100]
int reach_true_abs_clamp(void) {
    int x = __VERIFIER_nondet_int();
    __VERIFIER_assume(x > -1000 && x < 1000);
    int a = x < 0 ? -x : x;
    int c = a > 100 ? 100 : a;
    if (c < 0 || c > 100) {
        reach_error();
    }
    return c;
}

// 2. TRUE: inductive loop invariant proves s == 2 * n for symbolic n up to 1000
int reach_true_inductive_sum(void) {
    int n = __VERIFIER_nondet_int();
    __VERIFIER_assume(n >= 0 && n <= 1000);
    int s = 0;
    for (int i = 0; i < n; i++) {
        __VERIFIER_loop_invariant(i >= 0 && i <= n && s == i * 2);
        s += 2;
    }
    if (s != n * 2) {
        reach_error();
    }
    return s;
}

// 3. TRUE: bounded do-while exact triangle sum 0+1+2+3+4+5 == 15
int reach_true_dowhile_countdown(void) {
    int i = 0;
    int acc = 0;
    do {
        acc += i;
        i++;
    } while (i < 6);
    if (acc != 15) {
        reach_error();
    }
    return acc;
}

// 4. TRUE: switch fallthrough & default postcondition
int reach_true_switch_fallthrough(void) {
    int k = __VERIFIER_nondet_int();
    int r = 0;
    switch (k) {
        case 1:
        case 2:
            r = 10;
            break;
        case 3:
            r = 20;
            break;
        default:
            r = 30;
            break;
    }
    if (r < 10 || r > 30) {
        reach_error();
    }
    return r;
}

// 5. TRUE: bitvector algebraic identities
int reach_true_bitmask_parity(void) {
    int x = __VERIFIER_nondet_int();
    int z = x ^ x;
    int p = x & 1;
    if (z != 0 || (p != 0 && p != 1)) {
        reach_error();
    }
    return p;
}

// 6. TRUE: local array conditional sort pair
int reach_true_array_sorted_pair(void) {
    int a[4] = { 0, 0, 0, 0 };
    a[0] = __VERIFIER_nondet_int();
    a[1] = __VERIFIER_nondet_int();
    __VERIFIER_assume(a[0] >= -100 && a[0] <= 100 && a[1] >= -100 && a[1] <= 100);
    if (a[0] > a[1]) {
        int tmp = a[0];
        a[0] = a[1];
        a[1] = tmp;
    }
    if (a[0] > a[1]) {
        reach_error();
    }
    return a[1] - a[0];
}

// 7. FALSE(unreach-call): concrete witness x=7, y=5 satisfies 2*x + 3*y == 29
int reach_false_linear_witness(void) {
    int x = __VERIFIER_nondet_int();
    int y = __VERIFIER_nondet_int();
    __VERIFIER_assume(x >= 0 && x <= 50 && y >= 0 && y <= 50);
    if (x * 2 + y * 3 == 29 && x == 7) {
        reach_error();
    }
    return 0;
}

// 8. FALSE(unreach-call): __VERIFIER_assert violated at x == 42
int reach_false_assert_violated(void) {
    int x = __VERIFIER_nondet_int();
    __VERIFIER_assume(x >= 0 && x <= 100);
    __VERIFIER_assert(x * 2 != 84);
    return x;
}

// 9. FALSE(unreach-call): do-while reaches exact error condition acc == 10
int reach_false_dowhile_bug(void) {
    int i = 0;
    int acc = 0;
    do {
        acc += i;
        i++;
    } while (i < 5);
    if (acc == 10) {
        reach_error();
    }
    return acc;
}

// 10. FALSE(unreach-call): switch case reaches error
int reach_false_switch_bug(void) {
    int k = __VERIFIER_nondet_int();
    __VERIFIER_assume(k >= 0 && k <= 5);
    switch (k) {
        case 3:
            reach_error();
            break;
        default:
            break;
    }
    return k;
}

// 11. FALSE(unreach-call): bounded array loop hits target cell value
int reach_false_array_witness(void) {
    int a[4] = { 0, 0, 0, 0 };
    for (int i = 0; i < 4; i++) {
        a[i] = i * i;
    }
    if (a[3] == 9) {
        reach_error();
    }
    return a[3];
}

// 12. FALSE(unreach-call): struct field mutation hits reach_error
struct PairReach {
    int a;
    int b;
};

int reach_false_struct_field(void) {
    struct PairReach p = { 3, 4 };
    int k = __VERIFIER_nondet_int();
    __VERIFIER_assume(k >= 0 && k <= 20);
    p.a += k;
    if (p.a + p.b == 19) {
        reach_error();
    }
    return p.a;
}
