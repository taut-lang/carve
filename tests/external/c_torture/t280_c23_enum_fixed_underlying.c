#include <stdio.h>
#include <stdint.h>
enum Small : uint8_t { S_A = 1, S_B = 200 };
enum Signed16 : int16_t { N_A = -300, N_B = 300 };
int main(void) {
    enum Small a = S_B;
    enum Signed16 b = N_A;
    printf("t280:%zu,%zu,%u,%d\n", sizeof(a), sizeof(b), (unsigned)a, (int)b);
    return 0;
}
