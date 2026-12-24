#include <stdio.h>
#include <stdckdint.h>
#include <limits.h>

int main(void) {
    constexpr int base = 0b1010'0101;
    const int cv = base;
    typeof_unqual(cv) m = cv + 10;
    int r1 = 0, r2 = 0;
    bool ov1 = ckd_add(&r1, 100, m);
    bool ov2 = ckd_add(&r2, INT_MAX, 1);
    static_assert(base == 165);
    printf("t311:%d,%d,%d,%d\n", m, r1, (int)ov1, (int)ov2);
    return 0;
}
