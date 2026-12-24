#include <stdio.h>
static int sum_mat(int r, int c, int m[r][c]) {
    int s = 0;
    for (int i = 0; i < r; ++i)
        for (int j = 0; j < c; ++j)
            s += m[i][j] * (i + 1);
    return s;
}
int main(void) {
    int r = 3, c = 4;
    int a[r][c];
    for (int i = 0; i < r; ++i)
        for (int j = 0; j < c; ++j)
            a[i][j] = i * 10 + j + 1;
    printf("t263:%d\n", sum_mat(r, c, a));
    return 0;
}
