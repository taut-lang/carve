#include <stdio.h>
#include <stdalign.h>
#include <stdint.h>
struct Aligned32 { _Alignas(32) int x; int y; };
int main(void) {
    struct Aligned32 a = { 11, 22 };
    printf("t276:%zu,%zu,%d\n", sizeof(a), alignof(struct Aligned32), ((uintptr_t)&a % 32 == 0) ? 1 : 0);
    return 0;
}
