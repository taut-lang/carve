#include <stdio.h>

static int stencil2d(int rows, int cols) {
    int g[rows][cols];
    int nxt[rows][cols];
    for (int r = 0; r < rows; ++r)
        for (int c = 0; c < cols; ++c)
            g[r][c] = (r + 1) * 10 + c;
    for (int r = 0; r < rows; ++r) {
        for (int c = 0; c < cols; ++c) {
            if (r == 0 || c == 0 || r == rows - 1 || c == cols - 1) {
                nxt[r][c] = g[r][c];
            } else {
                nxt[r][c] = (g[r][c] * 2 + g[r - 1][c] + g[r + 1][c] + g[r][c - 1] + g[r][c + 1]) / 6;
            }
        }
    }
    int sum = 0;
    for (int r = 0; r < rows; ++r)
        for (int c = 0; c < cols; ++c)
            sum += nxt[r][c];
    return sum + (int)sizeof(g);
}

int main(void) {
    printf("t302:%d,%d\n", stencil2d(4, 5), stencil2d(5, 6));
    return 0;
}
