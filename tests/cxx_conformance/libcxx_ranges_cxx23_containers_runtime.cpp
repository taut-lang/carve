// Upstream LLVM 23.1.7 libc++ runtime parity suite:
// Deep C++23 <ranges> views & algorithms (zip, zip_transform, enumerate, chunk_by, adjacent<2>,
// stride, join, repeat, fold_left, ranges::to<std::vector>) + C++23 containers (<flat_map>,
// <flat_set>, <bitset>, <valarray>).
// Verified bit-exact at BOTH -O0 and -O2 against host clang++ -O2.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdio>
#include <flat_map>
#include <flat_set>
#include <ranges>
#include <string>
#include <valarray>
#include <vector>

int main() {
    std::vector<int> a = {1, 2, 3, 4};
    std::vector<int> b = {10, 20, 30, 40};

    int zip_sum = 0;
    for (auto [x, y] : std::views::zip(a, b)) {
        zip_sum += x * y;
    }

    int zt_sum = 0;
    for (int v : std::views::zip_transform([](int x, int y) { return x + y; }, a, b)) {
        zt_sum += v;
    }

    int enum_sum = 0;
    for (auto [idx, val] : std::views::enumerate(b)) {
        enum_sum += static_cast<int>(idx) * val;
    }

    std::vector<int> seq = {1, 1, 2, 2, 2, 3, 1};
    int chunk_cnt = 0;
    int chunk_sig = 0;
    for (auto ch : seq | std::views::chunk_by([](int x, int y) { return x == y; })) {
        chunk_cnt += 1;
        int cs = 0;
        for (int v : ch) cs += v;
        chunk_sig = chunk_sig * 10 + cs;
    }

    int adj_sum = 0;
    for (auto [u, v] : a | std::views::adjacent<2>) {
        adj_sum += u * 10 + v;
    }

    int stride_sum = 0;
    for (int v : seq | std::views::stride(2)) {
        stride_sum += v;
    }

    std::vector<std::vector<int>> nested = {{1, 2}, {3}, {4, 5}};
    int join_sum = 0;
    for (int v : nested | std::views::join) join_sum += v;

    int rep_sum = 0;
    for (int v : std::views::repeat(7, 4)) rep_sum += v;

    auto doubled = a | std::views::transform([](int x) { return x * 2; }) | std::ranges::to<std::vector>();
    int folded = std::ranges::fold_left(doubled, 5, [](int acc, int x) { return acc + x; });

    std::flat_map<int, int> fm;
    fm[3] = 30;
    fm[1] = 10;
    fm[2] = 20;
    fm.emplace(4, 40);
    int fm_sum = 0;
    for (const auto& [k, v] : fm) fm_sum = fm_sum * 100 + k * 10 + (v / 10);

    std::flat_set<int> fs = {5, 1, 3, 1, 5, 2};
    int fs_sum = 0;
    for (int x : fs) fs_sum = fs_sum * 10 + x;

    std::bitset<16> bs(0b1011001010100101ULL);
    bs.flip(0);
    bs.set(1);
    std::string bstr = bs.to_string();

    std::valarray<int> va = {1, 2, 3, 4};
    std::valarray<int> vb = {10, 20, 30, 40};
    std::valarray<int> vc = va * 2 + vb;

    std::printf("rc23:rng=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%zu|c=%d,%zu|%d,%zu|%zu,%s|%d,%d\n",
                zip_sum, zt_sum, enum_sum, chunk_cnt, chunk_sig,
                adj_sum, stride_sum, join_sum, rep_sum, folded, doubled.size(),
                fm_sum, fm.size(), fs_sum, fs.size(), bs.count(), bstr.c_str(), vc.sum(), vc.max());
    return 0;
}
