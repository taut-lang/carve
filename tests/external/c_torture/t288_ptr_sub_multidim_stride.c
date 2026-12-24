#include <stdio.h>
#include <stddef.h>
int main(void) {
    int m[4][5];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 5; ++j)
            m[i][j] = i * 10 + j;
    ptrdiff_t elem_diff = &m[3][2] - &m[1][1];
    ptrdiff_t row_diff = &m[3] - &m[1];
    int (*rp)[5] = m + 2;
    printf("t288:%td,%td,%d\n", elem_diff, row_diff, rp[1][4]);
    return 0;
}
