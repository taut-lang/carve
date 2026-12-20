#ifndef CARVE_ABI_CXX_INTEROP_HPP
#define CARVE_ABI_CXX_INTEROP_HPP

extern "C" int g_nt_ctor_cnt;
extern "C" int g_nt_dtor_cnt;

/* Trivial explicitly defaulted destructor: MUST pass & return in registers, NOT hidden SRet! */
struct TrivialDefaultDtor {
    int x;
    int y;
    ~TrivialDefaultDtor() = default;
};

/* Non-trivial self-referential class: MUST pass by hidden pointer preserving `this` identity! */
struct NonTrivialByVal {
    int x;
    int *self;
    NonTrivialByVal(int v) : x(v), self(&x) { g_nt_ctor_cnt++; }
    NonTrivialByVal(const NonTrivialByVal &o) : x(o.x + 1), self(&x) { g_nt_ctor_cnt++; }
    ~NonTrivialByVal() { g_nt_dtor_cnt++; }
};

/* Implicit non-triviality inherited from member `NonTrivialByVal`! */
struct ImplicitNtWrap {
    int tag;
    NonTrivialByVal inner;
};

/* Trivial C++ 3-double HFA: MUST delegate to Kova `cabi`/`cabi_ret` (AAPCS64 d0-d2 / SysV sret / Win64 sret)! */
struct TrivialHfaCxx {
    double a;
    double b;
    double c;
};

extern "C" TrivialDefaultDtor cxx_echo_trivial_dtor(TrivialDefaultDtor t);
extern "C" TrivialHfaCxx cxx_echo_trivial_hfa(TrivialHfaCxx h);
extern "C" int cxx_check_nt_byval(NonTrivialByVal v);
extern "C" int cxx_check_implicit_nt_wrap(ImplicitNtWrap w);
extern "C" NonTrivialByVal cxx_make_nt_byval(int v);

#endif
