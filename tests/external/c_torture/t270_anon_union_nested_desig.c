#include <stdio.h>
struct Node {
    int kind;
    union {
        struct { int x, y; };
        long long raw;
    };
};
int main(void) {
    struct Node n = { .kind = 2, .x = 13, .y = 29 };
    printf("t270:%d,%d,%d\n", n.kind, n.x, n.y);
    return 0;
}
