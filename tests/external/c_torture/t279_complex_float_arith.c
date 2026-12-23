#include <stdio.h>
#include <complex.h>
int main(void) {
    float _Complex a = 2.0f + 3.0f * I;
    float _Complex b = 4.0f - 1.0f * I;
    __real__ a += 1.0f;
    __imag__ b -= 1.0f;
    float _Complex r = a * b;
    printf("t279:%.1f,%.1f\n", (double)crealf(r), (double)cimagf(r));
    return 0;
}
