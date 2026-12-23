// carve-dg: exec std=c++20 diff=1 expect=dg269:10,20,30,42
#include <cstdio>

struct Vec3 { int x; int y; int z; };
struct Box { Vec3 pos; int id; };

int main() {
    Box b{ .pos{ .x{10}, .y{20}, .z{30} }, .id{42} };
    std::printf("dg269:%d,%d,%d,%d\n", b.pos.x, b.pos.y, b.pos.z, b.id);
    return 0;
}
