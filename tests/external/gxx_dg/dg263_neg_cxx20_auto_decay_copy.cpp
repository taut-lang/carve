// carve-dg: compile-fail std=c++20 err=E_CXX23_AUTO_DECAY
int main() {
    int x = 5;
    return auto(x);
}
