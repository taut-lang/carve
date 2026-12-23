// carve-dg: exec std=c++20 diff=1 expect=dg232:2,1,12
#include <cstdio>
template <typename T>
struct Counter {
    static int count;
    static int bias;
    Counter() { ++count; }
};
template <typename T> int Counter<T>::count = 0;
template <typename T> int Counter<T>::bias = 10;
int main() {
    Counter<int> a, b;
    Counter<double> c;
    std::printf("dg232:%d,%d,%d\n", Counter<int>::count, Counter<double>::count, Counter<int>::bias + Counter<int>::count);
    return 0;
}
