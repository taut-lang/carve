#include <stdio.h>
#if ('A' == 65) && ('\n' == 10) && (0x10 + 010 == 24) && ((1 ? 7 : 9) == 7)
#define CHAR_OK 1
#else
#define CHAR_OK 0
#endif
int main(void) {
    printf("t283:%d\n", CHAR_OK);
    return 0;
}
