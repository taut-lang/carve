// carve-dg: compile-fail std=c++20 err=E_CXX23_IF_CONSTEVAL
constexpr int f() {
    if consteval { return 1; } else { return 2; }
}
int main() { return f(); }
