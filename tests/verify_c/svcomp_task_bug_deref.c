// SV-COMP 2027 standalone task (Negative control: FALSE(valid-deref)):
// Heap use-after-free caught fail-closed by QF_ABV pointer-slice & freed-state tracking.

extern void *malloc(unsigned long sz);
extern void free(void *p);

int main(void) {
    int *p = (int *)malloc(4 * sizeof(int));
    if (p == (int *)0) {
        return 0;
    }
    p[0] = 123;
    free(p);
    int bad = p[0];
    return bad;
}
