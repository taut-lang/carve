#include "abi_cxx_interop.hpp"
#include <stdio.h>

extern "C" int g_nt_ctor_cnt = 0;
extern "C" int g_nt_dtor_cnt = 0;

int main() {
    TrivialDefaultDtor t;
    t.x = 7;
    t.y = 8;
    TrivialDefaultDtor rt = cxx_echo_trivial_dtor(t);

    TrivialHfaCxx h;
    h.a = 1.0; h.b = 2.0; h.c = 3.0;
    TrivialHfaCxx rh = cxx_echo_trivial_hfa(h);

    int r1 = 0;
    int r2 = 0;
    int r3 = 0;
    {
        NonTrivialByVal nt(41);
        r1 = cxx_check_nt_byval(nt);
        ImplicitNtWrap w{ 3, NonTrivialByVal(50) };
        r2 = cxx_check_implicit_nt_wrap(w);
        NonTrivialByVal made = cxx_make_nt_byval(70);
        r3 = ((made.self == &made.x) ? 1000 : 0) + made.x;
    }

    int bal = g_nt_ctor_cnt - g_nt_dtor_cnt;
    printf("CXX_INTEROP=%d,%d|%.2f,%.2f,%.2f|%d|%d|%d|BAL=%d\n",
           rt.x, rt.y, rh.a, rh.b, rh.c, r1, r2, r3, bal);
    if (rt.x != 17 || rt.y != 28) return 1;
    if (rh.a != 2.25 || rh.b != 4.50 || rh.c != 6.75) return 5;
    if (r1 != 1042) return 2;
    if (r2 != 10351) return 3;
    if (r3 != 1077) return 6;
    if (bal != 0 || g_nt_ctor_cnt < 4) return 4;
    return 0;
}
