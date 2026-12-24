#include <stdio.h>
#include <complex.h>
struct CItem { double _Complex z; int tag; };
int main(void) {
    struct CItem arr[2] = { { 1.0 + 2.0*I, 10 }, { 3.0 - 4.0*I, 20 } };
    double _Complex p = arr[0].z * arr[1].z;
    double _Complex q = arr[0].z / arr[1].z;
    double _Complex c = conj(arr[0].z);
    printf("t278:%.2f,%.2f,%.2f,%.2f,%.2f,%d\n",
           creal(p), cimag(p), creal(q), cimag(q), cimag(c), arr[0].tag + arr[1].tag);
    return 0;
}
