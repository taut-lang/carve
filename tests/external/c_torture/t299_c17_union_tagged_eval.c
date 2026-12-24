#include <stdio.h>

typedef struct {
    int kind; // 0=lit, 1=add, 2=mul
    union {
        int val;
        struct { int lhs; int rhs; };
    };
} Node;

static int eval(const Node *nodes, int id) {
    if (nodes[id].kind == 0) return nodes[id].val;
    int a = eval(nodes, nodes[id].lhs);
    int b = eval(nodes, nodes[id].rhs);
    return nodes[id].kind == 1 ? (a + b) : (a * b);
}

int main(void) {
    Node tree[5] = {
        { .kind = 0, .val = 7 },
        { .kind = 0, .val = 11 },
        { .kind = 1, .lhs = 0, .rhs = 1 },
        { .kind = 0, .val = 5 },
        { .kind = 2, .lhs = 2, .rhs = 3 }
    };
    printf("t299:%d,%d\n", eval(tree, 2), eval(tree, 4));
    return 0;
}
