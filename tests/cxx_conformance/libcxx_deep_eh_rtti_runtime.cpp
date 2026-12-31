// Upstream LLVM 23.1.7 libc++ runtime parity suite:
// Deep Itanium C++ ABI EH & RTTI conformance:
//   - Diamond virtual inheritance dynamic_cast, cross-casts, dynamic_cast<void*>
//   - Non-virtual ambiguous diamond dynamic_cast -> nullptr & unique cross-cast -> valid
//   - Private base dynamic_cast -> nullptr
//   - Failing reference dynamic_cast throwing std::bad_cast
//   - Polymorphic & cv-qualified typeid equality/inequality
//   - Multi-handler catch matching: virtual base ref, const primitive ref, derived->base ptr, const void*
//   - std::exception_ptr (`current_exception` / `rethrow_exception`), std::nested_exception
//     (`throw_with_nested` / `rethrow_if_nested`), and nested rethrow across RAII destructors (g_live == 0).
// Verified bit-exact at BOTH -O0 and -O2 against host clang++ -O2.
#include <cstdio>
#include <cstring>
#include <exception>
#include <stdexcept>
#include <typeinfo>

struct VBase {
    int vb;
    explicit VBase(int v) : vb(v) {}
    virtual ~VBase() = default;
    virtual int tag() const { return vb; }
};

struct Left : virtual VBase {
    int lv;
    Left(int v, int l) : VBase(v), lv(l) {}
    int tag() const override { return vb + lv; }
};

struct Right : virtual VBase {
    int rv;
    Right(int v, int r) : VBase(v), rv(r) {}
    int tag() const override { return vb + rv; }
};

struct Diamond : Left, Right {
    int dv;
    Diamond(int v, int l, int r, int d) : VBase(v), Left(v, l), Right(v, r), dv(d) {}
    int tag() const override { return vb + lv + rv + dv; }
};

struct NVBase {
    int x = 1;
    virtual ~NVBase() = default;
};
struct NVLeft : NVBase { int l = 2; };
struct NVRight : NVBase { int r = 3; };
struct SideEntry {
    int s = 9;
    virtual ~SideEntry() = default;
};
struct NVAmb : NVLeft, NVRight, SideEntry { int a = 4; };

struct PrivBase {
    int p = 5;
    virtual ~PrivBase() = default;
};
struct PrivDerived : private PrivBase, public SideEntry {
    int d = 6;
};

static int g_live = 0;
struct Guard {
    int id;
    explicit Guard(int i) : id(i) { ++g_live; }
    ~Guard() { --g_live; }
};

static int unwind_nested_level(const std::exception& e) {
    int depth = 1;
    try {
        std::rethrow_if_nested(e);
    } catch (const std::exception& inner) {
        depth += unwind_nested_level(inner);
    } catch (...) {
        depth += 100;
    }
    return depth;
}

int main() {
    Diamond d(10, 20, 30, 40);
    VBase* vb = &d;
    Left* lp = dynamic_cast<Left*>(vb);
    Right* rp = dynamic_cast<Right*>(lp);
    Left* lp2 = dynamic_cast<Left*>(rp);
    Diamond* dp = dynamic_cast<Diamond*>(vb);
    void* vp_from_r = dynamic_cast<void*>(rp);
    int void_eq = (vp_from_r == static_cast<void*>(&d)) ? 1 : 0;

    NVAmb amb;
    SideEntry* amb_side = &amb;
    NVBase* amb_cast = dynamic_cast<NVBase*>(amb_side);
    NVLeft* nvl = &amb;
    NVRight* nvr = dynamic_cast<NVRight*>(nvl);

    PrivDerived pd;
    SideEntry* pd_side = &pd;
    PrivBase* pb_fail = dynamic_cast<PrivBase*>(pd_side);

    // Reference dynamic_cast failure -> std::bad_cast
    int bad_cast_caught = 0;
    try {
        SideEntry& se_ref = pd;
        (void)dynamic_cast<Diamond&>(se_ref);
    } catch (const std::bad_cast&) {
        bad_cast_caught = 1;
    }

    // typeid on polymorphic & cv-qualified types
    int ti_poly = (typeid(*vb) == typeid(Diamond)) ? 1 : 0;
    int ti_cv_prim = (typeid(const int) == typeid(int)) ? 1 : 0;
    int ti_cv_cls = (typeid(const Diamond&) == typeid(Diamond)) ? 1 : 0;
    int ti_ptr_diff = (typeid(int*) != typeid(const int*)) ? 1 : 0;

    // Virtual-base catch from thrown Diamond
    int caught_vbase = -1;
    try {
        throw Diamond(11, 22, 33, 44);
    } catch (const VBase& e) {
        caught_vbase = e.vb * 100 + e.tag();
    } catch (...) {
        caught_vbase = -999;
    }

    // const int& catch
    int caught_cint = -1;
    try {
        throw 77;
    } catch (const int& x) {
        caught_cint = x;
    }

    // Pointer-conversion catches: Derived* -> const Left* and Derived* -> const void*
    int caught_ptr = -1;
    try {
        throw &d;
    } catch (const Left* p) {
        caught_ptr = p ? p->lv : -2;
    } catch (...) {
        caught_ptr = -3;
    }

    int caught_vptr = -1;
    try {
        throw &d;
    } catch (const void* p) {
        caught_vptr = (p == static_cast<const void*>(&d)) ? 1 : 0;
    } catch (...) {
        caught_vptr = -3;
    }

    // std::exception_ptr capture & rethrow across RAII guards
    std::exception_ptr eptr;
    try {
        Guard g0(0);
        throw std::runtime_error("captured_ep");
    } catch (...) {
        eptr = std::current_exception();
    }
    int eptr_ok = 0;
    if (eptr) {
        try {
            std::rethrow_exception(eptr);
        } catch (const std::runtime_error& re) {
            eptr_ok = (std::strcmp(re.what(), "captured_ep") == 0) ? 1 : 0;
        }
    }

    // std::nested_exception + RAII unwinding
    int nest_depth = 0;
    try {
        Guard g1(1);
        try {
            Guard g2(2);
            throw std::runtime_error("root_cause");
        } catch (...) {
            std::throw_with_nested(std::logic_error("outer_wrap"));
        }
    } catch (const std::exception& e) {
        nest_depth = unwind_nested_level(e);
    }

    // Nested `throw;` rethrow across RAII guards
    int rethrow_ok = 0;
    try {
        Guard g3(3);
        try {
            Guard g4(4);
            throw std::runtime_error("inner_err");
        } catch (const std::runtime_error&) {
            throw;
        }
    } catch (const std::exception& e) {
        rethrow_ok = (std::strcmp(e.what(), "inner_err") == 0) ? 1 : 0;
    }

    std::printf("ehrtti:dc=%d,%d,%d,%d,%d,%d,%d,%d,%d|ti=%d,%d,%d,%d|cat=%d,%d,%d,%d|eh=%d,%d,%d,%d\n",
                lp ? lp->lv : -1,
                rp ? rp->rv : -1,
                lp2 ? lp2->lv : -1,
                dp ? dp->dv : -1,
                void_eq,
                amb_cast ? 1 : 0,
                nvr ? nvr->r : -1,
                pb_fail ? 1 : 0,
                bad_cast_caught,
                ti_poly, ti_cv_prim, ti_cv_cls, ti_ptr_diff,
                caught_vbase, caught_cint, caught_ptr, caught_vptr,
                eptr_ok, nest_depth, rethrow_ok, g_live);
    return 0;
}
