// carve-dg: compile-fail std=c++17 err=E_CXX20_CONSTEVAL
consteval int sq(int x) { return x * x; }
int main() { return sq(3); }
