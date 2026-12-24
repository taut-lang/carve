#include <stdio.h>
#include <stdarg.h>

static int mix_fold(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int acc = 0;
    for (int i = 0; fmt[i] != '\0'; ++i) {
        if (fmt[i] == 'i') {
            acc += va_arg(ap, int);
        } else if (fmt[i] == 'd') {
            double v = va_arg(ap, double);
            acc += (int)(v * 10.0);
        } else if (fmt[i] == 'l') {
            long long v = va_arg(ap, long long);
            acc += (int)(v % 1000LL);
        }
    }
    va_end(ap);
    return acc;
}

int main(void) {
    int r1 = mix_fold("idli", 7, 2.5, 12345LL, 9);
    int r2 = mix_fold("ddi", 1.2, 3.4, -6);
    printf("t306:%d,%d\n", r1, r2);
    return 0;
}
