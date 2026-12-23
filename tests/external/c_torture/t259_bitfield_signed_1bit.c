#include <stdio.h>
struct Flags { signed int s1 : 1; unsigned int u1 : 1; signed int s3 : 3; };
int main(void) {
    struct Flags f = { -1, 1, -4 };
    int a = f.s1, b = f.u1, c = f.s3;
    f.s1 = 1;
    f.s3 += 7;
    printf("t259:%d,%d,%d,%d,%d\n", a, b, c, f.s1, f.s3);
    return 0;
}
