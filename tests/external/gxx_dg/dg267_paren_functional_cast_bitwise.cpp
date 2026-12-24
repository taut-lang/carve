// carve-dg: exec std=c++20 diff=1 expect=dg267:4,14,9
#include <cstdio>

enum class Bits : unsigned { A = 4, B = 6, C = 12 };

int main() {
    Bits x = Bits::B;
    Bits y = Bits::C;
    int r1 = (int(x) & int(y));
    int r2 = (int(x) | int(y));
    int r3 = (unsigned(9)) + (int(0));
    std::printf("dg267:%d,%d,%d\n", r1, r2, r3);
    return 0;
}
