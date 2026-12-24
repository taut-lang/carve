// Real-world ISO C++20/23 workload: Typed Expression Query Planner & Bytecode VM Pipeline
// Exercises ALL newly-fixed & deepened Carve ISO C++ capabilities bit-exact vs host `c++ -std=c++23 -O2`:
//   1. Multiple inheritance with covariant return factory (`DerivedNode*` -> non-zero-offset `IEval*`, incl. nullptr preservation)
//   2. Delegating constructor exception unwinding (`[except.ctor]/3`: target ctor completes -> throwing body runs `~TxGuard()`)
//   3. Anonymous union with non-trivial member + placement `new` & explicit `~T()` (`[class.dtor]/7`: zero double-dtor)
//   4. C++20 explicit template-parameter generic lambdas (`[]<typename T>(T a, T b)`)
//   5. Out-of-line static data member definitions on class templates (`template<typename T> int Registry<T>::created = 0;`)
//   6. C++17/20 unary right comma fold expressions with lambda calls (`([&](auto x){ ... }(args), ...)`)
//   7. C++23 deducing `this`, `std::expected`, `std::map`, and `if consteval`
#include <cstdio>
#include <cstdint>
#include <expected>
#include <map>
#include <new>
#include <vector>

namespace qvm {

// 1. Out-of-line static data member definition on a class template
template <typename Tag>
struct Metrics {
    static int created;
    static int destroyed;
    static void on_create() { ++created; }
    static void on_destroy() { ++destroyed; }
};

template <typename Tag> int Metrics<Tag>::created = 0;
template <typename Tag> int Metrics<Tag>::destroyed = 0;

struct PayloadTag {};
struct NodeTag {};

// 2. Non-trivial tracked payload stored inside an anonymous union with explicit placement new / ~T()
struct TrackedPayload {
    int64_t val;
    int tag;
    TrackedPayload(int64_t v, int t) : val(v), tag(t) { Metrics<PayloadTag>::on_create(); }
    TrackedPayload(const TrackedPayload& o) : val(o.val), tag(o.tag) { Metrics<PayloadTag>::on_create(); }
    ~TrackedPayload() { Metrics<PayloadTag>::on_destroy(); }
};

struct CellValue {
    enum class Kind : int { Empty = 0, Int = 1, Payload = 2 };
    Kind kind;
    union {
        int64_t raw_i64;
        TrackedPayload payload;
    };

    CellValue() : kind(Kind::Empty), raw_i64(0) {}
    explicit CellValue(int64_t v) : kind(Kind::Int), raw_i64(v) {}
    CellValue(int64_t v, int tag) : kind(Kind::Payload) {
        new (&payload) TrackedPayload(v, tag);
    }
    CellValue(const CellValue& o) : kind(o.kind), raw_i64(0) {
        if (kind == Kind::Int) raw_i64 = o.raw_i64;
        else if (kind == Kind::Payload) new (&payload) TrackedPayload(o.payload);
    }
    void reset() {
        if (kind == Kind::Payload) {
            payload.~TrackedPayload();
        }
        kind = Kind::Empty;
        raw_i64 = 0;
    }
    void set_payload(int64_t v, int tag) {
        reset();
        new (&payload) TrackedPayload(v, tag);
        kind = Kind::Payload;
    }
    int64_t as_i64() const {
        if (kind == Kind::Int) return raw_i64;
        if (kind == Kind::Payload) return payload.val + payload.tag * 10;
        return 0;
    }
    ~CellValue() { reset(); }
};

// 3. Multiple inheritance + covariant return pointer adjustment (non-zero secondary base offset + nullptr check)
struct DebugMeta {
    int64_t node_id;
    int64_t cost;
    DebugMeta(int64_t id, int64_t c) : node_id(id), cost(c) { Metrics<NodeTag>::on_create(); }
    virtual ~DebugMeta() { Metrics<NodeTag>::on_destroy(); }
    virtual int64_t meta_cost() const { return cost; }
};

struct IEval {
    int64_t bias;
    explicit IEval(int64_t b) : bias(b) {}
    virtual ~IEval() {}
    virtual int64_t eval(int64_t x) const = 0;
};

struct AffineNode : DebugMeta, IEval {
    int64_t scale;
    AffineNode(int64_t id, int64_t c, int64_t b, int64_t s)
        : DebugMeta(id, c), IEval(b), scale(s) {}
    int64_t eval(int64_t x) const override { return x * scale + bias + node_id; }
};

struct PlanFactory {
    virtual ~PlanFactory() {}
    virtual IEval* build(bool valid) = 0;
};

struct AffineFactory : PlanFactory {
    AffineNode node;
    AffineFactory(int64_t id, int64_t c, int64_t b, int64_t s) : node(id, c, b, s) {}
    AffineNode* build(bool valid) override {
        return valid ? &node : nullptr;
    }
};

// 4. Delegating constructor exception unwinding (`[except.ctor]/3`)
static int g_tx_dtor_runs = 0;

struct TxGuard {
    int tx_id;
    explicit TxGuard(int id) : tx_id(id) {}
    TxGuard(int id, bool fail_after_delegate) : TxGuard(id) {
        if (fail_after_delegate) {
            throw id * 100 + 7;
        }
    }
    ~TxGuard() { ++g_tx_dtor_runs; }
};

// 5. Unary right comma fold expression with lambda + C++20 explicit template-param generic lambda
template <typename... Args>
int64_t weighted_fold(int64_t factor, Args... args) {
    int64_t acc = 0;
    int64_t pos = 1;
    auto combine = []<typename T>(T a, T b) -> T { return a + b; };
    ([&](auto v) {
        auto doubled = combine(v, v);
        acc += static_cast<int64_t>(doubled) * pos * factor;
        ++pos;
    }(args), ...);
    return acc;
}

// 6. C++23 deducing `this` + `std::expected` + `std::map` query evaluator
struct QueryEngine {
    std::map<int, int64_t> bindings;

    std::expected<int64_t, int> eval_key(this const QueryEngine& self, int key, const IEval* op) {
        if (!op) return std::unexpected(-2);
        auto it = self.bindings.find(key);
        if (it == self.bindings.end()) return std::unexpected(-1);
        return op->eval(it->second);
    }
};

constexpr int64_t ct_schema_magic(int a, int b) {
    if consteval {
        return static_cast<int64_t>(a) * 1000 + b;
    }
    return static_cast<int64_t>(a) * 10 + b;
}

} // namespace qvm

static_assert(qvm::ct_schema_magic(7, 42) == 7042);

int main() {
    int64_t cell_sum = 0;
    {
        qvm::CellValue c1(25);
        qvm::CellValue c2(100, 3);
        c1.set_payload(50, 4);
        qvm::CellValue c3(c2);
        cell_sum = c1.as_i64() + c2.as_i64() + c3.as_i64();
    }
    int payload_live = qvm::Metrics<qvm::PayloadTag>::created - qvm::Metrics<qvm::PayloadTag>::destroyed;

    qvm::AffineFactory af(5, 12, 100, 3);
    qvm::PlanFactory* pf = &af;
    qvm::IEval* ev_ok = pf->build(true);
    qvm::IEval* ev_null = pf->build(false);

    qvm::QueryEngine qe;
    qe.bindings[10] = 7;
    qe.bindings[20] = 11;
    qe.bindings[30] = 15;
    auto r1 = qe.eval_key(20, ev_ok);
    auto r2 = qe.eval_key(99, ev_ok);
    auto r3 = qe.eval_key(10, ev_null);

    int caught_tx = 0;
    try {
        qvm::TxGuard tx(9, true);
        (void)tx;
    } catch (int code) {
        caught_tx = code;
    }

    auto tpl_lam = []<typename T>(T a, T b) { return a + b; };
    int i_sum = tpl_lam(12, 30);
    int d_sum = static_cast<int>(tpl_lam(1.75, 2.25) * 100.0);
    int64_t fold_res = qvm::weighted_fold(2, 1, 2.5, 3, 4.5);

    std::printf("rw08:cell=%lld,plive=%d,pcr=%d|cov=%lld,%d,%d,%d|tx=%d,%d|lam=%d,%d,fold=%lld\n",
                (long long)cell_sum,
                payload_live,
                qvm::Metrics<qvm::PayloadTag>::created,
                (long long)r1.value(),
                r2.error(),
                r3.error(),
                ev_null == nullptr ? 1 : 0,
                caught_tx,
                qvm::g_tx_dtor_runs,
                i_sum,
                d_sum,
                (long long)fold_res);
    return 0;
}
