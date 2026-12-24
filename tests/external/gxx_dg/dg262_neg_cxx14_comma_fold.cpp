// carve-dg: compile-fail std=c++14 err=E_CXX17_FOLD_EXPR
template <typename... Args>
int f(Args... args) {
    int s = 0;
    ((s += args), ...);
    return s;
}
int main() { return f(1, 2); }
