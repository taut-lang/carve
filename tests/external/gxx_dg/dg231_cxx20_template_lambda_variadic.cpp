// carve-dg: exec std=c++20 diff=1 expect=dg231:3,15,4,10
#include <cstdio>
int main() {
    auto count_and_sum = []<typename... Ts>(Ts... xs) {
        int s = (0 + ... + (int)xs);
        return (int)sizeof...(Ts) * 100 + s;
    };
    int r1 = count_and_sum(4, 5, 6);
    int r2 = count_and_sum(1, 2, 3, 4);
    std::printf("dg231:%d,%d,%d,%d\n", r1 / 100, r1 % 100, r2 / 100, r2 % 100);
    return 0;
}
