// SV-COMP 2027 standalone task (Negative control: FALSE(no-overflow)):
// Pre-optimization signed 32-bit integer overflow caught BEFORE any optimizer can fold `a + 1 > a`.

extern int __VERIFIER_nondet_int(void);

int main(void) {
    int a = __VERIFIER_nondet_int();
    int b = __VERIFIER_nondet_int();
    int r = (a + 1 > a) ? (a <= b ? a : b) : a;
    return r == 0 ? 0 : 1;
}
