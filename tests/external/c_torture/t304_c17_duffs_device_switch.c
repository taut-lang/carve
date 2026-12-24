#include <stdio.h>

static int duff_sum(const int *a, int n) {
    int sum = 0;
    int i = 0;
    switch (n & 3) {
        case 0: while (i < n) { sum += a[i++];
        case 3:                 sum += a[i++];
        case 2:                 sum += a[i++];
        case 1:                 sum += a[i++];
                }
    }
    return sum;
}

int main(void) {
    int arr[11] = { 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37 };
    printf("t304:%d,%d,%d,%d\n", duff_sum(arr, 1), duff_sum(arr, 4), duff_sum(arr, 7), duff_sum(arr, 11));
    return 0;
}
