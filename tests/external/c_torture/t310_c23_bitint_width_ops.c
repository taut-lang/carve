#include <stdio.h>

int main(void) {
    unsigned _BitInt(24) a = 0xFFFFFFu;
    unsigned _BitInt(24) b = a + 5u;
    _BitInt(24) s = -1000;
    _BitInt(24) t = s * 3 + 500;
    unsigned _BitInt(48) big = ((unsigned _BitInt(48))0x123456u << 20) | 0x789u;
    printf("t310:%u,%d,%llu\n", (unsigned)b, (int)t, (unsigned long long)(big & 0xFFFFFFu));
    return 0;
}
