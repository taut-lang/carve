#include <stdio.h>
struct Entry { int id; int vals[3]; };
static struct Entry table[4] = {
    [2] = { .id = 20, .vals = { [1] = 7, [2] = 9 } },
    [0] = { .vals = { 1, 2, 3 }, .id = 5 },
};
int main(void) {
    int s = 0;
    for (int i = 0; i < 4; ++i)
        s += table[i].id * 100 + table[i].vals[0] + table[i].vals[1] * 2 + table[i].vals[2] * 3;
    printf("t267:%d\n", s);
    return 0;
}
