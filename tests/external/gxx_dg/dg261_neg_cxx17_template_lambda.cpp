// carve-dg: compile-fail std=c++17 err=E_CXX20_LAMBDA_TPL
int main() {
    auto f = []<typename T>(T x) { return x; };
    return f(1);
}
