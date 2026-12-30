// Real-World C++23 Upstream LLVM libc++ Corpus Workload (`rw10`):
// End-to-end telemetry aggregator combining:
//   - Virtual-diamond polymorphic metric nodes + dynamic_cast cross-casts + typeid
//   - std::shared_ptr / std::weak_ptr / enable_shared_from_this node registry
//   - Deep C++23 <ranges> pipeline (zip, zip_transform, enumerate, chunk_by, adjacent<2>,
//     join, fold_left, ranges::to<std::vector>) + C++23 <flat_map>, <flat_set>, <bitset>, <valarray>
//   - Deterministic multi-threaded aggregation (thread, condition_variable, promise/future, shared_mutex)
//   - Deep Itanium EH (std::nested_exception, std::exception_ptr, virtual-base catch, RAII guards)
//   - Report formatting via std::ostringstream + std::iomanip + std::format + custom std::formatter<T>.
// Verified bit-exact at BOTH -O0 and -O2 against host clang++ -O2.
#include <algorithm>
#include <bitset>
#include <condition_variable>
#include <cstdio>
#include <cstring>
#include <exception>
#include <flat_map>
#include <flat_set>
#include <format>
#include <future>
#include <iomanip>
#include <memory>
#include <mutex>
#include <ranges>
#include <shared_mutex>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <typeinfo>
#include <valarray>
#include <vector>

struct VNode {
    int base_id;
    explicit VNode(int id) : base_id(id) {}
    virtual ~VNode() = default;
    virtual int score() const { return base_id; }
};

struct CpuFacet : virtual VNode {
    int cpu_load;
    CpuFacet(int id, int c) : VNode(id), cpu_load(c) {}
    int score() const override { return base_id + cpu_load; }
};

struct MemFacet : virtual VNode {
    int mem_mb;
    MemFacet(int id, int m) : VNode(id), mem_mb(m) {}
    int score() const override { return base_id + mem_mb; }
};

struct HostNode : CpuFacet, MemFacet, std::enable_shared_from_this<HostNode> {
    int weight;
    HostNode(int id, int c, int m, int w)
        : VNode(id), CpuFacet(id, c), MemFacet(id, m), weight(w) {}
    int score() const override { return base_id + cpu_load + mem_mb + weight; }
    std::shared_ptr<HostNode> pin() { return shared_from_this(); }
};

struct MetricSummary {
    int host_score;
    int range_sig;
    int worker_sum;
    double ratio;
};

template <>
struct std::formatter<MetricSummary> {
    constexpr auto parse(std::format_parse_context& ctx) { return ctx.begin(); }
    auto format(const MetricSummary& s, std::format_context& ctx) const {
        return std::format_to(ctx.out(), "H={} R={} W={} Q={:.2f}",
                              s.host_score, s.range_sig, s.worker_sum, s.ratio);
    }
};

static int g_guard_live = 0;
struct ScopeGuard {
    ScopeGuard() { ++g_guard_live; }
    ~ScopeGuard() { --g_guard_live; }
};

static int count_nested(const std::exception& e) {
    int d = 1;
    try {
        std::rethrow_if_nested(e);
    } catch (const std::exception& inner) {
        d += count_nested(inner);
    }
    return d;
}

int main() {
    // 1. Polymorphic virtual-diamond + shared_ptr/weak_ptr/enable_shared_from_this + dynamic_cast cross-cast
    std::weak_ptr<HostNode> weak_h;
    int rtti_ok = 0;
    int host_score = 0;
    {
        auto hn = std::make_shared<HostNode>(5, 20, 40, 10);
        weak_h = hn;
        auto pinned = hn->pin();
        VNode* vn = pinned.get();
        CpuFacet* cf = dynamic_cast<CpuFacet*>(vn);
        MemFacet* mf = dynamic_cast<MemFacet*>(cf);
        HostNode* back = dynamic_cast<HostNode*>(mf);
        rtti_ok = (back && mf && typeid(*vn) == typeid(HostNode) && pinned.use_count() == 2) ? 1 : 0;
        host_score = back ? back->score() + mf->mem_mb : -1;
    }
    int weak_dead = weak_h.expired() ? 1 : 0;

    // 2. C++23 ranges + flat_map / flat_set / bitset / valarray
    std::vector<int> samples = {2, 2, 5, 5, 5, 3};
    std::vector<int> weights = {10, 10, 20, 20, 20, 30};

    int zt_acc = std::ranges::fold_left(
        std::views::zip_transform([](int s, int w) { return s * w; }, samples, weights),
        0,
        [](int a, int b) { return a + b; }
    );
    int adj_acc = 0;
    for (auto [u, v] : samples | std::views::adjacent<2>) adj_acc += (u == v ? u : v * 2);

    std::vector<std::vector<int>> buckets = {{1, 3}, {2, 4, 6}};
    auto flat_vals = buckets | std::views::join | std::ranges::to<std::vector>();
    std::flat_set<int> uniq(flat_vals.begin(), flat_vals.end());
    std::flat_map<int, int> hist;
    for (auto [idx, val] : std::views::enumerate(flat_vals)) {
        hist[static_cast<int>(idx)] = val * 10;
    }
    int hist_sum = 0;
    for (const auto& [k, v] : hist) hist_sum += k + v;

    std::bitset<16> flags(0b0011010101100101ULL);
    flags.flip(2);
    std::valarray<int> va = {3, 6, 9};
    std::valarray<int> vb = {1, 2, 3};
    int val_sum = (va * 2 + vb).sum();

    int range_sig = zt_acc + adj_acc + static_cast<int>(uniq.size()) * 100 + hist_sum
                    + static_cast<int>(flags.count()) + val_sum;

    // 3. Deterministic worker thread + shared_mutex + promise/future
    std::mutex mtx;
    std::condition_variable cv;
    int step = 0;
    int worker_acc = 0;
    std::shared_mutex smtx;
    std::thread th([&]() {
        for (int i = 1; i <= 4; ++i) {
            std::unique_lock<std::mutex> lk(mtx);
            cv.wait(lk, [&]() { return step == i; });
            {
                std::unique_lock<std::shared_mutex> sl(smtx);
                worker_acc += i * 15;
            }
            step = -i;
            cv.notify_one();
        }
    });
    for (int i = 1; i <= 4; ++i) {
        std::unique_lock<std::mutex> lk(mtx);
        step = i;
        cv.notify_one();
        cv.wait(lk, [&]() { return step == -i; });
    }
    th.join();

    std::promise<int> pr;
    auto fu = pr.get_future();
    std::thread th2([p = std::move(pr)]() mutable { p.set_value(25); });
    int prom_v = fu.get();
    th2.join();
    int read_acc = 0;
    {
        std::shared_lock<std::shared_mutex> sl(smtx);
        read_acc = worker_acc + prom_v;
    }

    // 4. Nested exception + exception_ptr + virtual-base catch + RAII leak check
    int eh_depth = 0;
    std::exception_ptr ep;
    try {
        ScopeGuard g1;
        try {
            ScopeGuard g2;
            throw std::runtime_error("sensor_timeout");
        } catch (...) {
            std::throw_with_nested(std::logic_error("pipeline_abort"));
        }
    } catch (...) {
        ep = std::current_exception();
    }
    if (ep) {
        try {
            std::rethrow_exception(ep);
        } catch (const std::exception& e) {
            eh_depth = count_nested(e);
        }
    }
    int vcatch = 0;
    try {
        throw HostNode(1, 2, 3, 4);
    } catch (const VNode& v) {
        vcatch = v.score();
    }

    // 5. Render final report via std::ostringstream + std::format + custom std::formatter<MetricSummary>
    std::ostringstream oss;
    oss << std::hex << std::setw(4) << std::setfill('0') << (range_sig & 0xffff);
    MetricSummary ms{host_score, range_sig, read_acc, static_cast<double>(host_score) / 8.0};
    std::string report = std::format("rw10:{}|hex={}|rtti={},{},eh={},{},live={}",
                                     ms, oss.str(), rtti_ok, weak_dead, eh_depth, vcatch, g_guard_live);
    std::printf("%s\n", report.c_str());
    return 0;
}
