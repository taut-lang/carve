#include <stdio.h>

#define INF 1000000

int main(void) {
    int w[6][6] = {
        {0, 4, 2, 0, 0, 0},
        {0, 0, 1, 5, 0, 0},
        {0, 0, 0, 8, 10, 0},
        {0, 0, 0, 0, 2, 6},
        {0, 0, 0, 0, 0, 3},
        {0, 0, 0, 0, 0, 0}
    };
    int dist[6], vis[6] = {0};
    for (int i = 0; i < 6; ++i) dist[i] = INF;
    dist[0] = 0;
    for (int iter = 0; iter < 6; ++iter) {
        int u = -1;
        for (int i = 0; i < 6; ++i) {
            if (!vis[i] && (u < 0 || dist[i] < dist[u])) u = i;
        }
        if (u < 0 || dist[u] == INF) break;
        vis[u] = 1;
        for (int v = 0; v < 6; ++v) {
            if (w[u][v] > 0 && dist[u] + w[u][v] < dist[v]) {
                dist[v] = dist[u] + w[u][v];
            }
        }
    }
    printf("t308:%d,%d,%d,%d,%d\n", dist[1], dist[2], dist[3], dist[4], dist[5]);
    return 0;
}
