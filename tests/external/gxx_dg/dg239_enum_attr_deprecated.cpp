// carve-dg: exec std=c++23 diff=1 expect=dg239:1,2
#include <cstdio>
enum [[deprecated]] OldStyle { OS_A = 1, OS_B = 2 };
enum class [[nodiscard]] NewCode { OK = 2 };
int main() {
    OldStyle a = OS_A;
    NewCode b = NewCode::OK;
    std::printf("dg239:%d,%d\n", (int)a, (int)b);
    return 0;
}
