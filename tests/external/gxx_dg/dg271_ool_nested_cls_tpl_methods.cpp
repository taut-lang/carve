// carve-dg: exec std=c++20 diff=1 expect=dg271:89,23
#include <cstdio>

template <typename T>
struct Outer {
    template <typename U>
    struct Inner {
        T a;
        U b;
        int mix() const;
        operator int() const;
    };
};

template <typename T>
template <typename U>
int Outer<T>::Inner<U>::mix() const {
    return static_cast<int>(a) * 16 + static_cast<int>(b);
}

template <typename T>
template <typename U>
Outer<T>::Inner<U>::operator int() const {
    return static_cast<int>(a) + static_cast<int>(b) * 2;
}

int main() {
    Outer<int>::Inner<short> cell{5, 9};
    std::printf("dg271:%d,%d\n", cell.mix(), static_cast<int>(cell));
    return 0;
}
