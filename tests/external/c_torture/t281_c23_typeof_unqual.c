#include <stdio.h>
int main(void) {
    const int x = 42;
    typeof_unqual(x) y = x;
    y += 8;
    typeof(y) z = y * 2;
    printf("t281:%d,%d,%d\n", x, y, z);
    return 0;
}
