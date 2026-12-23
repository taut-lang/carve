#include <stdio.h>
#include <stdarg.h>
static double mix_va(int n, ...) {
    va_list ap;
    va_start(ap, n);
    double acc = 0.0;
    for (int i = 0; i < n; ++i) {
        if (i % 2 == 0) acc += va_arg(ap, int);
        else acc += va_arg(ap, double);
    }
    va_end(ap);
    return acc;
}
int main(void) {
    printf("t275:%.2f\n", mix_va(6, 10, 1.5, 20, 2.25, 30, 0.75));
    return 0;
}
