#include <stdio.h>
int main(void) {
    int adj[8][8] = {{0}};
    int indeg[8] = {0};
    int edges[10][2] = { {0,2}, {0,3}, {1,3}, {1,4}, {2,5}, {3,5}, {3,6}, {4,6}, {5,7}, {6,7} };
    for (int e = 0; e < 10; ++e) {
        adj[edges[e][0]][edges[e][1]] = 1;
        indeg[edges[e][1]]++;
    }
    int order[8], q[8], qh = 0, qt = 0, out_n = 0;
    for (int i = 0; i < 8; ++i) if (indeg[i] == 0) q[qt++] = i;
    while (qh < qt) {
        int u = q[qh++];
        order[out_n++] = u;
        for (int v = 0; v < 8; ++v) {
            if (adj[u][v] && --indeg[v] == 0) q[qt++] = v;
        }
    }
    int hash = 0;
    for (int i = 0; i < out_n; ++i) hash = hash * 10 + order[i];
    printf("t292:%d,%d\n", out_n, hash);
    return 0;
}
