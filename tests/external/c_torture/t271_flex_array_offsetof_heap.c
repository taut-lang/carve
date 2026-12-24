#include <stdio.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
struct Packet { uint16_t len; uint8_t tag; int data[]; };
int main(void) {
    struct Packet *p = (struct Packet*)malloc(offsetof(struct Packet, data) + 5 * sizeof(int));
    p->len = 5; p->tag = 9;
    int sum = 0;
    for (int i = 0; i < 5; ++i) { p->data[i] = (i + 1) * 11; sum += p->data[i]; }
    printf("t271:%zu,%zu,%d\n", sizeof(struct Packet), offsetof(struct Packet, data), sum);
    free(p);
    return 0;
}
