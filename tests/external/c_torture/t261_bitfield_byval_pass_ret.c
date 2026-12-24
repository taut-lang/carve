#include <stdio.h>
struct Pack { unsigned int a : 5; unsigned int b : 11; signed int c : 16; };
static struct Pack transform(struct Pack p) {
    p.a = (p.a + 3) & 31u;
    p.b += 100u;
    p.c = -p.c;
    return p;
}
int main(void) {
    struct Pack x = { 30u, 500u, -1234 };
    struct Pack y = transform(x);
    printf("t261:%u,%u,%d\n", y.a, y.b, y.c);
    return 0;
}
