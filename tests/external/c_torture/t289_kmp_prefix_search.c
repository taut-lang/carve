#include <stdio.h>
#include <string.h>
static int kmp_count(const char *txt, const char *pat) {
    int n = (int)strlen(txt), m = (int)strlen(pat);
    int pi[32] = {0};
    for (int i = 1, j = 0; i < m; ++i) {
        while (j > 0 && pat[i] != pat[j]) j = pi[j - 1];
        if (pat[i] == pat[j]) ++j;
        pi[i] = j;
    }
    int hits = 0;
    for (int i = 0, j = 0; i < n; ++i) {
        while (j > 0 && txt[i] != pat[j]) j = pi[j - 1];
        if (txt[i] == pat[j]) ++j;
        if (j == m) { ++hits; j = pi[j - 1]; }
    }
    return hits;
}
int main(void) {
    printf("t289:%d,%d\n", kmp_count("ababaababaaba", "aba"), kmp_count("aaaaaaa", "aaa"));
    return 0;
}
