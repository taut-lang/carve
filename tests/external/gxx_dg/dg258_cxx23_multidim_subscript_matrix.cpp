// carve-dg: exec std=c++23 diff=1 expect=dg258:127
#include <cstdio>
struct Mat3 {
    int data[9];
    int& operator[](int r, int c) { return data[r * 3 + c]; }
    int operator[](int r, int c) const { return data[r * 3 + c]; }
};
int main() {
    Mat3 m{{0}};
    for (int r = 0; r < 3; ++r)
        for (int c = 0; c < 3; ++c)
            m[r, c] = (r + 1) * 10 + c;
    int s = m[0, 0] + m[1, 1] + m[2, 2] + m[2, 0] + m[0, 2] + m[1, 2];
    std::printf("dg258:%d\n", s);
    return 0;
}
