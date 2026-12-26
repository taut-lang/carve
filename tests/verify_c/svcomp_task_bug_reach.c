// SV-COMP 2027 standalone task (Negative control: FALSE(unreach-call)):
// Reachable reach_error() on specific nondet witness x == 42 && y == 100.

extern void reach_error(void);
extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_assume(int cond);

int main(void) {
    int x = __VERIFIER_nondet_int();
    int y = __VERIFIER_nondet_int();
    __VERIFIER_assume(x >= 0 && x <= 100 && y >= 0 && y <= 200);
    if (x * 2 + 16 == y && x == 42) {
        reach_error();
    }
    return 0;
}
