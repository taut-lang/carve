#include <stdio.h>

typedef struct { int x; int y; } Pt;
typedef struct { Pt pts[4]; int weight; } Quad;

static int quad_score(const Quad *q) {
    int s = 0;
    for (int i = 0; i < 4; ++i) s += q->pts[i].x * 3 + q->pts[i].y * 5;
    return s * q->weight;
}

int main(void) {
    int s1 = quad_score(&(Quad){
        .weight = 4,
        .pts = { [0] = { .x = 1, .y = 2 }, [2] = { .y = 7, .x = 3 }, [3] = { 5, 6 } }
    });
    int arr[6] = { [1] = 10, [4] = 40, [2] = 20 };
    int sum = 0;
    for (int i = 0; i < 6; ++i) sum += arr[i];
    printf("t301:%d,%d\n", s1, sum);
    return 0;
}
