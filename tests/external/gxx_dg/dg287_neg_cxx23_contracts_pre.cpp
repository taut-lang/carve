// carve-dg: compile-fail std=c++23 err=E_CXX26_CONTRACTS
int inc(int x) pre(x >= 0) { return x + 1; }
int main() { return inc(5); }
