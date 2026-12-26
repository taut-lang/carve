// Unmodified upstream LLVM 23.1.7 libc++ runtime parity test: sequence containers & FIFO queue
// Exercises `<list>` (`push_back`/`push_front`/`sort`/`unique`/`reverse`), `<forward_list>`
// (`push_front`/`sort`/`unique`/`reverse`), `<deque>` (`push_back`/`push_front`/`operator[]`),
// and `<queue>` (`std::queue<int>` FIFO over `std::deque<int>`), natively under `-stdlib=libc++ -std=c++20`
// at BOTH `-O0` and `-O2` (bit-exact vs `clang++ -O2`).
#include <cstdio>
#include <deque>
#include <forward_list>
#include <list>
#include <queue>

int main() {
    std::list<int> ls;
    ls.push_back(30);
    ls.push_back(10);
    ls.push_back(20);
    ls.push_front(20);
    ls.push_back(10);
    ls.sort();
    ls.unique();
    ls.reverse();
    int lsum = 0;
    int lseq = 0;
    for (int x : ls) {
        lseq = lseq * 100 + x;
        lsum += x;
    }

    std::forward_list<int> fl;
    fl.push_front(30);
    fl.push_front(10);
    fl.push_front(20);
    fl.push_front(10);
    fl.sort();
    fl.unique();
    fl.reverse();
    int fseq = 0;
    for (int x : fl) {
        fseq = fseq * 100 + x;
    }

    std::deque<int> d;
    d.push_back(20);
    d.push_front(10);
    d.push_back(30);

    std::queue<int> q;
    q.push(100);
    q.push(200);
    q.push(300);
    int f1 = q.front();
    q.pop();
    int f2 = q.front();

    std::printf("seq:ls=%d,%zu,%d|fl=%d|dq=%d,%d,%d,%zu|q=%d,%d,%zu\n",
                lseq, ls.size(), lsum,
                fseq,
                d[0], d[1], d[2], d.size(),
                f1, f2, q.size());
    return 0;
}
