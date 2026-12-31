// tests/verify_c/svcomp_overflow_suite.c — SV-COMP 2027 NoOverflows Suite (12 tasks: 6 TRUE, 6 FALSE(no-overflow))

extern int __VERIFIER_nondet_int(void);
extern unsigned int __VERIFIER_nondet_uint(void);
extern void __VERIFIER_assume(int cond);
extern void __VERIFIER_loop_invariant(int inv);

// 1. TRUE: guarded signed 32-bit addition
int ovf_true_guarded_add(void) {
    int a = __VERIFIER_nondet_int();
    int b = __VERIFIER_nondet_int();
    __VERIFIER_assume(a >= -1000000 && a <= 1000000 && b >= -1000000 && b <= 1000000);
    return a + b;
}

// 2. TRUE: overflow-free midpoint calculation lo + (hi - lo) / 2
int ovf_true_midpoint_safe(void) {
    int lo = __VERIFIER_nondet_int();
    int hi = __VERIFIER_nondet_int();
    __VERIFIER_assume(lo >= 0 && hi >= lo && hi <= 2147483647);
    return lo + (hi - lo) / 2;
}

// 3. TRUE: guarded signed division and modulo excluding 0 and INT_MIN / -1
int ovf_true_guarded_div(void) {
    int a = __VERIFIER_nondet_int();
    int b = __VERIFIER_nondet_int();
    __VERIFIER_assume(b != 0 && !(a == (-2147483647 - 1) && b == -1));
    int q = a / b;
    int r = a % b;
    return q == 0 ? r : q;
}

// 4. TRUE: guarded non-negative signed shift within safe width
int ovf_true_guarded_shift(void) {
    int a = __VERIFIER_nondet_int();
    int s = __VERIFIER_nondet_int();
    __VERIFIER_assume(a >= 0 && a <= 65535 && s >= 0 && s <= 14);
    int l = a << s;
    int r = l >> s;
    return r;
}

// 5. TRUE: unsigned modular wraparound is well-defined in ISO C
int ovf_true_unsigned_wrap(void) {
    unsigned int u = __VERIFIER_nondet_uint();
    unsigned int v = __VERIFIER_nondet_uint();
    unsigned int w = (u + v) - u;
    return w == v ? 1 : 0;
}

// 6. TRUE: inductive loop with guaranteed overflow-free accumulation
int ovf_true_inductive_scaled(void) {
    int n = __VERIFIER_nondet_int();
    __VERIFIER_assume(n >= 0 && n <= 1000);
    int acc = 0;
    for (int i = 0; i < n; i++) {
        __VERIFIER_loop_invariant(i >= 0 && i <= n && acc == i * 3);
        acc += 3;
    }
    return acc;
}

// 7. FALSE(no-overflow): unguarded signed 32-bit addition INT_MAX + 1
int ovf_false_sadd32(void) {
    int a = __VERIFIER_nondet_int();
    return a + 1;
}

// 8. FALSE(no-overflow): unary negation of INT_MIN
int ovf_false_int_min_neg(void) {
    int a = __VERIFIER_nondet_int();
    return -a;
}

// 9. FALSE(no-overflow): signed division missing INT_MIN / -1 guard
int ovf_false_int_min_div_neg1(void) {
    int a = __VERIFIER_nondet_int();
    int b = __VERIFIER_nondet_int();
    __VERIFIER_assume(b != 0);
    return a / b;
}

// 10. FALSE(no-overflow): division by zero
int ovf_false_div_zero(void) {
    int a = __VERIFIER_nondet_int();
    int b = __VERIFIER_nondet_int();
    __VERIFIER_assume(a >= 0 && a <= 100 && b >= 0 && b <= 10);
    return a / b;
}

// 11. FALSE(no-overflow): out-of-range shift count s == 32
int ovf_false_shift_oob(void) {
    int x = __VERIFIER_nondet_int();
    int s = __VERIFIER_nondet_int();
    __VERIFIER_assume(x >= 0 && x <= 10 && s >= 0 && s <= 32);
    return x >> s;
}

// 12. FALSE(no-overflow): signed left-shift of negative LHS
int ovf_false_signed_neg_lshift(void) {
    int x = __VERIFIER_nondet_int();
    __VERIFIER_assume(x >= -10 && x <= 10);
    return x << 1;
}
