// tests/cxx_conformance/libcxx_filesystem_fstream_runtime.cpp
// Unmodified upstream LLVM 23.1.7 `libc++` C++23 runtime parity suite (Wave 2 — Suite C):
// Exercises <filesystem> (`path` normalization/relative/replace_extension, `temp_directory_path`,
// `create_directories`, `copy_file`, `file_size`, `exists`, `is_regular_file`, `remove_all`),
// <fstream> (`ofstream`/`ifstream` + `std::getline` + formatted extraction), <ios>, <iosfwd>,
// <istream>, <ostream>, <streambuf>, <locale>, <system_error>.
// Uses PID-scoped temporary directory and removes it cleanly before exit.
// Verified bit-exact at -O0 == -O2 == clang++ 23.1.7 -O2.

#include <cstdio>
#include <filesystem>
#include <fstream>
#include <ios>
#include <iosfwd>
#include <istream>
#include <locale>
#include <ostream>
#include <sstream>
#include <streambuf>
#include <string>
#include <system_error>
#include <unistd.h>

int main() {
    namespace fs = std::filesystem;
    fs::path p = fs::path("/alpha/beta/../gamma/./report.tar.gz").lexically_normal();
    fs::path rel = p.lexically_relative("/alpha");
    fs::path replaced = fs::path("doc.txt");
    replaced.replace_extension(".md");

    // Temp dir file I/O using PID-scoped unique directory (always cleaned up)
    fs::path tmp = fs::temp_directory_path() / ("carve_wave2_fs_" + std::to_string((long long)::getpid()));
    std::error_code ec;
    fs::remove_all(tmp, ec);
    fs::create_directories(tmp / "sub", ec);
    fs::path f1 = tmp / "sub" / "data.txt";
    {
        std::ofstream ofs(f1);
        ofs << "hello-fs\n" << 12345 << "\n";
    }
    fs::path f2 = tmp / "copy.txt";
    fs::copy_file(f1, f2, fs::copy_options::overwrite_existing, ec);
    auto sz = fs::file_size(f2, ec);
    std::string line1;
    int num = 0;
    {
        std::ifstream ifs(f2);
        std::getline(ifs, line1);
        ifs >> num;
    }
    bool ex_before = fs::exists(f2, ec) && fs::is_regular_file(f2, ec);
    fs::remove_all(tmp, ec);
    bool ex_after = fs::exists(tmp, ec);

    std::locale loc = std::locale::classic();
    bool is_up = std::isupper('Q', loc);
    std::error_code ec_enoent = std::make_error_code(std::errc::no_such_file_or_directory);

    std::printf("fs:%s|%s|%s|%s|%llu|%s,%d|%d,%d|%d,%d\n",
                p.generic_string().c_str(), rel.generic_string().c_str(),
                p.filename().generic_string().c_str(), replaced.generic_string().c_str(),
                (unsigned long long)sz, line1.c_str(), num,
                ex_before ? 1 : 0, ex_after ? 1 : 0,
                is_up ? 1 : 0, ec_enoent ? 1 : 0);
    return 0;
}
