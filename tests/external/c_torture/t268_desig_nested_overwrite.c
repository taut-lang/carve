#include <stdio.h>
struct S { int a[4]; struct { int x, y; } p; };
int main(void) {
    struct S s = {
        .a = { 1, 2, 3, 4 },
        .p = { 10, 20 },
        .a[2] = 99,
        .p.y = 77
    };
    printf("t268:%d,%d,%d,%d;%d,%d\n", s.a[0], s.a[1], s.a[2], s.a[3], s.p.x, s.p.y);
    return 0;
}
