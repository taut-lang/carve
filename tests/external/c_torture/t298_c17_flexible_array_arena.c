#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>

typedef struct {
    uint32_t count;
    uint32_t tag;
    int32_t data[];
} FlexVec;

int main(void) {
    uint32_t n = 12;
    FlexVec *v = (FlexVec *)malloc(sizeof(FlexVec) + n * sizeof(int32_t));
    if (!v) return 1;
    v->count = n;
    v->tag = 0x42u;
    int64_t sum = 0;
    for (uint32_t i = 0; i < n; ++i) {
        v->data[i] = (int32_t)(i * i - 3 * i + 7);
        sum += v->data[i];
    }
    printf("t298:%zu,%u,%lld,%d\n", sizeof(FlexVec), v->tag, (long long)sum, v->data[n - 1]);
    free(v);
    return 0;
}
