// carve-dg: exec std=c++20 diff=1 expect=dg276:1,0
#include <cstdio>

static int g_dtor_hits = 0;
static int g_live = 0;

struct IosRoot {
    IosRoot() { g_live += 1; }
    virtual ~IosRoot() { g_live -= 1; g_dtor_hits += 1; }
};

template <typename T> struct OStr;
template <typename T>
struct BasicIosT : public IosRoot {
    OStr<T> *tie() const { return nullptr; }
    ~BasicIosT() override {}
};

template <typename T>
struct OStr : virtual public BasicIosT<T> {
    ~OStr() override;
};

template <typename T>
OStr<T>::~OStr() {}

template <typename T>
struct IStr : virtual public BasicIosT<T> {
    ~IStr() override {}
};

int main() {
    {
        IStr<char> is;
        OStr<char> os;
        (void)is;
        (void)os;
    }
    std::printf("dg276:%d,%d\n", g_dtor_hits == 2 ? 1 : 0, g_live);
    return 0;
}
