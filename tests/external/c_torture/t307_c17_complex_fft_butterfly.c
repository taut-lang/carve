#include <stdio.h>
#include <complex.h>

int main(void) {
    double _Complex x[4] = { 1.0 + 2.0 * I, 3.0 - 1.0 * I, -2.0 + 4.0 * I, 0.5 + 0.5 * I };
    double _Complex w = 0.0 - 1.0 * I;
    double _Complex y0 = x[0] + x[2];
    double _Complex y2 = x[0] - x[2];
    double _Complex y1 = x[1] + w * x[3];
    double _Complex y3 = x[1] - w * x[3];
    double _Complex z = (y0 * y1 + y2 * conj(y3)) / (2.0 + 1.0 * I);
    int re_i = (int)(creal(z) * 100.0);
    int im_i = (int)(cimag(z) * 100.0);
    printf("t307:%d,%d\n", re_i, im_i);
    return 0;
}
