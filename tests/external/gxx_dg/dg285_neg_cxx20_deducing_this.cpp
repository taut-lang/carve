// carve-dg: compile-fail std=c++20 err=E_CXX23_DEDUCING_THIS
struct S {
    int x;
    int get(this const S& self) { return self.x; }
};
int main() { S s{1}; return s.get(); }
