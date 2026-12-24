#include <stdio.h>
#define RAW_STR(x) #x
#define EXP_STR(x) RAW_STR(x)
#define JOIN2(a, b) a##b
#define JOIN(a, b) JOIN2(a, b)
#define TOKEN_VAL 77
int main(void) {
    int JOIN(num_, 77) = 123;
    printf("t285:%s,%s,%d\n", RAW_STR(TOKEN_VAL), EXP_STR(TOKEN_VAL), num_77);
    return 0;
}
