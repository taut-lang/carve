#include <stdio.h>
#include <stdint.h>

typedef struct {
    signed int a : 5;
    unsigned int b : 6;
    signed int c : 9;
    unsigned int d : 12;
} PackedBits;

static int sum_bits(PackedBits p) {
    return p.a * 100 + (int)p.b * 10 + p.c + (int)p.d;
}

int main(void) {
    PackedBits p = { .a = -13, .b = 45u, .c = -211, .d = 3099u };
    PackedBits q = { .a = 15, .b = 63u, .c = 255, .d = 4095u };
    p.a += 3;
    q.c -= 300;
    printf("t295:%zu,%d,%d,%d,%d\n", sizeof(PackedBits), p.a, q.c, sum_bits(p), sum_bits(q));
    return 0;
}
