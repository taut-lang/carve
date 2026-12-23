#include <stdio.h>

int main(void) {
    int a[3][4];
    int b[4][3];
    int c[3][3] = {{0}};
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 4; ++j) {
            a[i][j] = (i + 1) * 5 + j * 2;
            b[j][i] = (j + 2) * 3 - i;
        }
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            for (int k = 0; k < 4; ++k)
                c[i][j] += a[i][k] * b[k][j];
    int tr = 0, off_sum = 0;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j) {
            if (i == j) tr += c[i][j];
            else off_sum += c[i][j];
        }
    printf("t297:%d,%d,%d\n", tr, off_sum, c[2][1]);
    return 0;
}
