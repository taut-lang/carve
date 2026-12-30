// Upstream LLVM 23.1.7 libc++ runtime parity suite:
// Regular expressions (`<regex>`): `std::regex`, `std::regex_search` with capture groups,
// `std::regex_match`, `std::regex_constants::icase`, `std::sregex_iterator`, and
// `std::regex_replace` with back-reference format substitutions (`$1:$2`).
// Verified bit-exact at BOTH -O0 and -O2 against host clang++ -O2.
#include <cstdio>
#include <regex>
#include <string>

int main() {
    std::string text = "item=42, code=99, next=7";
    std::regex pat("([a-z]+)=([0-9]+)");
    std::smatch m;
    bool found = std::regex_search(text, m, pat);
    bool full = std::regex_match(std::string("abc123"), std::regex("[a-z]+[0-9]+"));
    bool icase_ok = std::regex_match(std::string("HelloWorld"),
                                     std::regex("helloworld", std::regex_constants::icase));
    int sum = 0;
    int cnt = 0;
    for (std::sregex_iterator it(text.begin(), text.end(), pat), end; it != end; ++it) {
        cnt += 1;
        sum += std::stoi((*it)[2].str());
    }
    std::string rep = std::regex_replace(text, pat, "$1:$2");
    std::printf("rx:%u,%d,%d,%d,%s,%s,%d,%d|%s\n",
                pat.mark_count(),
                found ? 1 : 0,
                full ? 1 : 0,
                icase_ok ? 1 : 0,
                found ? m[1].str().c_str() : "",
                found ? m[2].str().c_str() : "",
                cnt,
                sum,
                rep.c_str());
    return 0;
}
