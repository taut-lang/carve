// SV-COMP 2027 standalone task (Negative control: UNKNOWN fail-closed):
// Symbolic unbounded loop WITHOUT an inductive invariant MUST fail closed as UNKNOWN, NEVER TRUE!

extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_assume(int cond);

int main(void) {
    int n = __VERIFIER_nondet_int();
    __VERIFIER_assume(n >= 0 && n <= 1000);
    int s = 0;
    for (int i = 0; i < n; i++) {
        s += 1;
    }
    return s == n ? 0 : 1;
}
