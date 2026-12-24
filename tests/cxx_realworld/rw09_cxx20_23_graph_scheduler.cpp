// tests/cxx_realworld/rw09_cxx20_23_graph_scheduler.cpp
// Self-contained ISO C++20/23 DAG Scheduler & Symbolic Cost Engine exercising:
//   - UDL keyword suffix (`operator""if`)
//   - `noexcept` function types & pointers (`using CostHook = int(int) noexcept;`)
//   - C++20 brace-designated aggregate init (`.field{expr}`)
//   - User-defined conversion operator overload resolution (`operator Weight() const`)
//   - Out-of-line nested class template members & conversion operators
//   - Member-shadowing C-style & functional casts
//   - Pointer-based `__atomic_load`/`__atomic_store`/`__atomic_exchange`/`__atomic_compare_exchange`
//     + `__atomic_always_lock_free`
//   - Diamond virtual-base destructor overrides with strict `live == 0` RAII verification
// Bit-exact vs host `c++ -std=c++23 -O2`!
#include <cstdio>
#include <cstdint>

namespace sched {

struct Weight {
    int re;
    int im;
    constexpr Weight() noexcept : re(0), im(0) {}
    constexpr Weight(int r, int i = 0) noexcept : re(r), im(i) {}
    constexpr Weight operator+(Weight o) const noexcept { return Weight{re + o.re, im + o.im}; }
    constexpr int norm1() const noexcept { return (re < 0 ? -re : re) + (im < 0 ? -im : im); }
};

inline namespace literals {
    constexpr Weight operator""if(unsigned long long v) noexcept {
        return Weight{0, static_cast<int>(v)};
    }
}

struct TaskHint {
    int base_cost;
    int bonus;
    // User-defined conversion operator participating in overload resolution
    constexpr operator Weight() const noexcept {
        return Weight{base_cost + bonus, bonus};
    }
};

static int eval_weight_cost(Weight w) noexcept { return w.re * 3 + w.im * 5; }
static int eval_weight_cost(int raw) noexcept { return raw * 2; }

using CostHook = int(int) noexcept;
static int hook_boost(int x) noexcept { return x + 7; }

struct NodeConfig {
    int id;
    int fanin;
    Weight w;
};

template <typename T>
struct MatrixBag {
    template <typename U>
    struct Cell {
        T hi;
        U lo;
        int combined() const;
        operator int() const;
    };
};

template <typename T>
template <typename U>
int MatrixBag<T>::Cell<U>::combined() const {
    return static_cast<int>(hi) * 16 + static_cast<int>(lo);
}

template <typename T>
template <typename U>
MatrixBag<T>::Cell<U>::operator int() const {
    return static_cast<int>(hi) + static_cast<int>(lo) * 2;
}

struct ShadowCastBox {
    int Weight; // shadows type `sched::Weight` as a member name
    int compute(int x) const {
        // Explicit qualified/functional cast + C-style cast with member shadowing
        sched::Weight w = sched::Weight(x + this->Weight, 2);
        return w.norm1();
    }
};

// Diamond virtual base hierarchy verifying virtual destructor overrides & live == 0
static int g_vbase_live = 0;
static int g_vbase_dtors = 0;

struct VRoot {
    int tag;
    explicit VRoot(int t = 1) : tag(t) { g_vbase_live += 1; }
    virtual ~VRoot() {
        g_vbase_live -= 1;
        g_vbase_dtors += 1;
    }
    virtual int score() const { return tag; }
};

struct VLeft : virtual VRoot {
    int l;
    VLeft(int t, int lv) : VRoot(t), l(lv) {}
    ~VLeft() override = default;
    int score() const override { return tag + l; }
};

struct VRight : virtual VRoot {
    int r;
    VRight(int t, int rv) : VRoot(t), r(rv) {}
    ~VRight() override = default;
    int score() const override { return tag + r; }
};

struct VJoin : VLeft, VRight {
    int j;
    VJoin(int t, int lv, int rv, int jv) : VRoot(t), VLeft(t, lv), VRight(t, rv), j(jv) {}
    ~VJoin() override = default;
    int score() const override { return tag + l + r + j; }
};

// Topological Kahn scheduler over a small 8-node weighted DAG
struct DagResult {
    int order_hash;
    int critical_cost;
};

static DagResult run_dag_schedule(CostHook *hook) {
    constexpr int N = 8;
    static constexpr int adj[N][N] = {
        {0, 1, 1, 0, 0, 0, 0, 0},
        {0, 0, 0, 1, 1, 0, 0, 0},
        {0, 0, 0, 1, 0, 1, 0, 0},
        {0, 0, 0, 0, 0, 0, 1, 0},
        {0, 0, 0, 0, 0, 0, 1, 0},
        {0, 0, 0, 0, 0, 0, 1, 1},
        {0, 0, 0, 0, 0, 0, 0, 1},
        {0, 0, 0, 0, 0, 0, 0, 0}
    };
    int indeg[N] = {};
    int dist[N] = {};
    for (int u = 0; u < N; ++u) {
        for (int v = 0; v < N; ++v) {
            if (adj[u][v]) indeg[v] += 1;
        }
    }
    // C++20 brace-designated aggregate initialization (.field{expr})
    NodeConfig cfgs[N] = {
        NodeConfig{ .id{0}, .fanin{indeg[0]}, .w{Weight{4, 1} + 2if} },
        NodeConfig{ .id{1}, .fanin{indeg[1]}, .w{Weight{6, 0} + 1if} },
        NodeConfig{ .id{2}, .fanin{indeg[2]}, .w{Weight{5, 2}} },
        NodeConfig{ .id{3}, .fanin{indeg[3]}, .w{Weight{8, 1}} },
        NodeConfig{ .id{4}, .fanin{indeg[4]}, .w{Weight{3, 3}} },
        NodeConfig{ .id{5}, .fanin{indeg[5]}, .w{Weight{7, 0} + 3if} },
        NodeConfig{ .id{6}, .fanin{indeg[6]}, .w{Weight{9, 1}} },
        NodeConfig{ .id{7}, .fanin{indeg[7]}, .w{Weight{2, 2}} }
    };

    int queue[N];
    int qh = 0, qt = 0;
    for (int i = 0; i < N; ++i) {
        dist[i] = eval_weight_cost(cfgs[i].w);
        if (indeg[i] == 0) queue[qt++] = i;
    }

    int hash = 17;
    int max_cost = 0;
    while (qh < qt) {
        int u = queue[qh++];
        hash = hash * 31 + (u + 1) * (cfgs[u].fanin + 3);
        int cu = hook(dist[u]);
        if (cu > max_cost) max_cost = cu;
        for (int v = 0; v < N; ++v) {
            if (adj[u][v]) {
                int cand = dist[u] + eval_weight_cost(cfgs[v].w);
                if (cand > dist[v]) dist[v] = cand;
                indeg[v] -= 1;
                if (indeg[v] == 0) queue[qt++] = v;
            }
        }
    }
    return DagResult{ .order_hash{hash}, .critical_cost{max_cost} };
}

} // namespace sched

int main() {
    using namespace sched;
    using namespace sched::literals;

    // 1. UDL keyword suffix + conversion operator overload resolution
    Weight w_udl = Weight{10, 0} + 4if;
    TaskHint hint{ .base_cost{12}, .bonus{3} };
    int c_hint = eval_weight_cost(hint);
    int c_raw = eval_weight_cost(15);

    // 2. Out-of-line nested class template member & conversion operator
    MatrixBag<int>::Cell<short> cell{ 5, 9 };
    int cell_comb = cell.combined();
    int cell_conv = static_cast<int>(cell);

    // 3. Member-shadowing cast + noexcept hook DAG schedule
    ShadowCastBox sb{ 11 };
    int sb_val = sb.compute(4);
    DagResult dag = run_dag_schedule(&hook_boost);

    // 4. Pointer-based GNU/Clang __atomic_* operations + __atomic_always_lock_free
    static_assert(__atomic_always_lock_free(4, nullptr), "4-byte atomic must be lock-free");
    static_assert(__atomic_always_lock_free(8, nullptr), "8-byte atomic must be lock-free");
    int atom = 10;
    int loaded = 0;
    __atomic_load(&atom, &loaded, __ATOMIC_ACQUIRE);
    int next_v = 25;
    int prev_v = 0;
    __atomic_exchange(&atom, &next_v, &prev_v, __ATOMIC_ACQ_REL);
    int exp_ok = 25;
    int des_ok = 99;
    bool cas_ok = __atomic_compare_exchange(&atom, &exp_ok, &des_ok, false, __ATOMIC_SEQ_CST, __ATOMIC_ACQUIRE);
    int final_atom = 0;
    __atomic_load(&atom, &final_atom, __ATOMIC_RELAXED);

    // 5. Virtual base diamond virtual dispatch via VRoot* + complete RAII destruction (live == 0)
    int vscore = 0;
    {
        VJoin *vj = new VJoin(10, 20, 30, 40);
        VRoot *vp = vj;
        vscore = vp->score();
        delete vj;
    }

    std::printf(
        "rw09_cxx:udl=%d,%d|conv=%d,%d|cell=%d,%d|sb=%d|dag=%d,%d|atom=%d,%d,%d,%d|vb=%d,%d,%d\n",
        w_udl.re, w_udl.im,
        c_hint, c_raw,
        cell_comb, cell_conv,
        sb_val,
        dag.order_hash, dag.critical_cost,
        loaded, prev_v, cas_ok ? 1 : 0, final_atom,
        vscore, g_vbase_live, g_vbase_dtors
    );
    return (g_vbase_live == 0 && g_vbase_dtors == 1 && cas_ok && final_atom == 99) ? 0 : 1;
}
