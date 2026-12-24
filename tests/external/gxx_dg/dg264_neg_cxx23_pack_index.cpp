// carve-dg: compile-fail std=c++23 err=E_CXX26_PACK_INDEX
template <typename... Ts>
using First = Ts...[0];
int main() { First<int> x = 0; return x; }
