#include <stdio.h>
#include <stdint.h>
union Reg {
    uint32_t raw;
    struct {
        uint32_t low : 8;
        uint32_t mid : 12;
        uint32_t high : 12;
    };
};
int main(void) {
    union Reg r = { .raw = 0 };
    r.low = 0xAB;
    r.mid = 0xCDE;
    r.high = 0x123;
    printf("t260:%08x:%x,%x,%x\n", r.raw, r.low, r.mid, r.high);
    return 0;
}
