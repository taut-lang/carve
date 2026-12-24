#include <stdio.h>
struct Pair { int a, b; };
int main(void) {
    int sum = 0;
    for (int i = 0; i < 6; ++i) {
        struct Pair *p = &(struct Pair){ .a = i, .b = i * i };
        p->a += 2;
        sum += p->a + p->b;
    }
    printf("t269:%d\n", sum);
    return 0;
}
