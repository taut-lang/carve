#include <stdio.h>
#define KIND(x) _Generic((x), int: 1, const int: 2, int*: 3, const int*: 4, double: 5, default: 9)
int main(void) {
    const int ci = 5;
    int arr[3] = {1, 2, 3};
    const int carr[3] = {1, 2, 3};
    printf("t277:%d,%d,%d,%d\n", KIND(ci), KIND(arr), KIND(carr), KIND(1.5));
    return 0;
}
