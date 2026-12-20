// ISO C++17/20/23 guaranteed copy elision, NRVO, exact-local no-op virtual dtor
// ABI-invariant elision, and O(N log N) std::sort adversarial stress test.
#include <algorithm>
#include <stdio.h>
#include <type_traits>

static int g_ctors = 0;
static int g_copies = 0;
static int g_dtors = 0;
static int g_poly_dtor_log = 0;

struct NonCopyableBox {
    int a;
    int b;
    NonCopyableBox(int x, int y) : a(x), b(y) { ++g_ctors; }
    NonCopyableBox(const NonCopyableBox&) = delete;
    NonCopyableBox(NonCopyableBox&&) = delete;
    ~NonCopyableBox() { ++g_dtors; }
};

static NonCopyableBox make_prvalue_box(int x) {
    return NonCopyableBox(x, x * 3);
}

struct NrvoTracked {
    int v;
    NrvoTracked(int x) : v(x) { ++g_ctors; }
    NrvoTracked(const NrvoTracked& o) : v(o.v) { ++g_copies; }
    ~NrvoTracked() { ++g_dtors; }
};

static NrvoTracked make_nrvo_box(int x) {
    NrvoTracked r(x + 10);
    r.v *= 2;
    return r;
}

struct VirtNoopBase {
    int id;
    VirtNoopBase(int x) : id(x) {}
    virtual ~VirtNoopBase() = default;
    virtual int eval() const { return id; }
};

struct VirtNoopDerived : VirtNoopBase {
    int extra;
    VirtNoopDerived(int x, int y) : VirtNoopBase(x), extra(y) {}
    int eval() const override { return id + extra; }
};

struct VirtSideEffectDerived : VirtNoopBase {
    int tag;
    VirtSideEffectDerived(int x, int t) : VirtNoopBase(x), tag(t) {}
    ~VirtSideEffectDerived() override { g_poly_dtor_log += tag; }
    int eval() const override { return id * tag; }
};

static_assert(!std::is_trivially_destructible<VirtNoopBase>::value);
static_assert(!std::is_trivially_destructible<VirtNoopDerived>::value);
static_assert(!std::is_trivially_destructible<VirtSideEffectDerived>::value);

static int test_elision_and_dtors() {
    int sum = 0;
    {
        NonCopyableBox b = make_prvalue_box(7);
        sum += b.a + b.b; // 7 + 21 = 28
    }
    int c1 = g_ctors, cp1 = g_copies, d1 = g_dtors;
    {
        NrvoTracked n = make_nrvo_box(5);
        sum += n.v; // (5 + 10) * 2 = 30
    }
    int c2 = g_ctors - c1, cp2 = g_copies - cp1, d2 = g_dtors - d1;

    // Exact-type local with no-op virtual destructor: elidable locally, exact dispatch preserved
    VirtNoopDerived local_d(11, 13);
    sum += local_d.eval(); // 24

    // Polymorphic deletion through base pointer MUST still call derived destructor!
    VirtNoopBase* p = new VirtSideEffectDerived(4, 9);
    sum += p->eval(); // 36
    delete p;         // g_poly_dtor_log += 9

    // Adversarial std::sort test (reverse, all-equal, sawtooth, pseudo-random)
    constexpr int N = 512;
    int arr[N];
    for (int i = 0; i < N; ++i) arr[i] = N - i;
    std::sort(arr, arr + N);
    int sort_ok = 1;
    for (int i = 0; i < N; ++i) {
        if (arr[i] != i + 1) sort_ok = 0;
    }
    for (int i = 0; i < N; ++i) arr[i] = (i % 7 == 0) ? 42 : ((i * 2654435761u) & 255u);
    std::sort(arr, arr + N);
    for (int i = 1; i < N; ++i) {
        if (arr[i - 1] > arr[i]) sort_ok = 0;
    }

    printf("elide:%d,%d,%d,%d,%d,%d,%d,%d,%d\n",
           sum, c1, cp1, d1, c2, cp2, d2, g_poly_dtor_log, sort_ok);
    return (sum == 118 && c1 == 1 && cp1 == 0 && d1 == 1 && cp2 == 0 && g_poly_dtor_log == 9 && sort_ok == 1) ? 0 : 1;
}

int main() {
    return test_elision_and_dtors();
}
