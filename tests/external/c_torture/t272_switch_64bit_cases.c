#include <stdio.h>
#include <stdint.h>
static int classify(uint64_t x) {
    switch (x) {
        case 0x100000001ULL: return 1;
        case 0x200000001ULL: return 2;
        case 1ULL: return 3;
        default: return 0;
    }
}
int main(void) {
    printf("t272:%d,%d,%d,%d\n",
           classify(1ULL), classify(0x100000001ULL),
           classify(0x200000001ULL), classify(99ULL));
    return 0;
}
