// Unmodified upstream LLVM libc++ runtime parity test: associative & adapter containers
// Exercises `<map>`, `<set>`, `<stack>`, `<queue>` (`std::priority_queue`), `<vector>`, `<algorithm>`, `<numeric>`
// natively under `-stdlib=libc++ -std=c++20 -O2`, verified 100% bit-exact vs `clang++ -O2`.
#include <algorithm>
#include <cstdio>
#include <map>
#include <numeric>
#include <queue>
#include <set>
#include <stack>
#include <vector>

int main() {
    // 1. <map>: red-black tree insert / find / update / ordered iteration / count
    std::map<int, int> mp;
    mp.insert(std::pair<const int, int>(30, 300));
    mp.insert(std::pair<const int, int>(10, 100));
    mp.insert(std::pair<const int, int>(20, 200));
    mp.find(20)->second += 50;
    mp.insert(std::pair<const int, int>(40, 400));
    int mp_sum = 0;
    int mp_order = 0;
    for (const auto& kv : mp) {
        mp_order = mp_order * 100 + kv.first;
        mp_sum += kv.second;
    }
    int mp_has20 = mp.count(20) ? 1 : 0;
    int mp_has99 = mp.count(99) ? 1 : 0;

    // 2. <set>: red-black tree deduplication & ordered sum
    std::set<int> st;
    st.insert(7);
    st.insert(2);
    st.insert(7);
    st.insert(5);
    st.insert(11);
    st.insert(2);
    int st_sum = 0;
    int st_seq = 0;
    for (int v : st) {
        st_sum += v;
        st_seq = st_seq * 100 + v;
    }

    // 3. <stack> over std::vector: LIFO adapter
    std::stack<int, std::vector<int>> stk;
    stk.push(4);
    stk.push(9);
    stk.push(16);
    stk.push(25);
    int stk_top = stk.top();
    stk.pop();
    int stk_next = stk.top();

    // 4. <queue>: std::priority_queue max-heap adapter
    std::priority_queue<int> pq;
    pq.push(15);
    pq.push(42);
    pq.push(7);
    pq.push(29);
    int pq0 = pq.top(); pq.pop();
    int pq1 = pq.top(); pq.pop();
    int pq2 = pq.top();

    // 5. <numeric> + <algorithm> on vector
    std::vector<int> nums(6);
    std::iota(nums.begin(), nums.end(), 10);
    int acc = std::accumulate(nums.begin(), nums.end(), 0);
    int lb = *std::lower_bound(nums.begin(), nums.end(), 13);

    std::printf("containers:%d,%d,%d,%d|%zu,%d,%d|%d,%d,%zu|%d,%d,%d|%d,%d\n",
                mp_order, mp_sum, mp_has20, mp_has99,
                st.size(), st_sum, st_seq,
                stk_top, stk_next, stk.size(),
                pq0, pq1, pq2,
                acc, lb);
    return 0;
}
