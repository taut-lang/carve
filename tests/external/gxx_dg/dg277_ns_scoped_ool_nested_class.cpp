// carve-dg: exec std=c++20 diff=1 expect=dg277:1,0
#include <cstdio>

namespace myfs {
inline namespace v1 {
struct OtherIter { int dummy; };

class Path {
public:
    class iterator;
};

class Path::iterator {
    int pos_;
public:
    explicit iterator(int p) : pos_(p) {}
    friend bool operator==(const iterator&, const iterator&);
};

inline bool operator==(const Path::iterator& a, const Path::iterator& b) {
    return a.pos_ == b.pos_;
}
}
}

int main() {
    myfs::Path::iterator a(5), b(5), c(9);
    std::printf("dg277:%d,%d\n", (a == b) ? 1 : 0, (a == c) ? 1 : 0);
    return 0;
}
