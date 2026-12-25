// Unmodified upstream LLVM 23.1.7 libc++ runtime parity test: hash & string-keyed associative containers
// Exercises `<unordered_map>`, `<unordered_set>`, `<map>`, `<string>` with structured bindings,
// `operator[]` implicit `const char* -> std::string` conversion, `insert`, `emplace`, `erase`, `find`,
// natively under `-stdlib=libc++ -std=c++20` at BOTH `-O0` and `-O2` (bit-exact vs `clang++ -O2`).
#include <cstdio>
#include <map>
#include <string>
#include <unordered_map>
#include <unordered_set>

int main() {
    std::unordered_map<int, int> um;
    um[1] = 10;
    um[2] = 20;
    um[1] += 5;
    um.insert({4, 40});
    um.emplace(3, 30);
    int sum = 0;
    for (const auto& [k, v] : um) {
        sum += k * 100 + v;
    }
    um.erase(2);

    std::unordered_set<int> us;
    us.insert(7);
    us.insert(7);
    us.insert(11);
    us.insert(19);

    std::unordered_map<std::string, int> sm;
    sm["alpha"] = 7;
    sm["beta"] = 13;

    std::map<std::string, int> mp;
    mp["x"] = 100;
    mp["y"] = 200;

    std::printf("hash:%d,%zu,%d,us=%zu,%zu|sm:%d,%d,%zu|mp:%d,%d,%zu\n",
                sum, um.size(), (int)(um.find(3) != um.end()),
                us.size(), us.count(11),
                sm["alpha"], sm["beta"], sm.size(),
                mp["x"], mp["y"], mp.size());
    return 0;
}
