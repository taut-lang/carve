#include <stdio.h>
#include <stdint.h>
struct __attribute__((packed)) PBF {
    uint8_t tag : 3;
    uint16_t mid : 11;
    uint8_t tail : 2;
};
int main(void) {
    struct PBF p = { 5, 1337, 3 };
    p.mid += 10;
    printf("t258:%zu:%u,%u,%u\n", sizeof(p), (unsigned)p.tag, (unsigned)p.mid, (unsigned)p.tail);
    return 0;
}
