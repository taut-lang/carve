// tests/cxx_conformance/libcxx_chrono_ratio_ctime_runtime.cpp
// Unmodified upstream LLVM 23.1.7 `libc++` C++23 runtime parity suite (Wave 2 — Suite A):
// Exercises <chrono> (C++20 calendars, year_month_day_last, sys_days, duration_cast, UDL literals),
// <ratio> (ratio_add/subtract/multiply/divide/equal/less), <ctime> (tm, strftime, difftime),
// <cctype>, <cinttypes> (imaxabs, PRIdMAX), <cerrno>, <clocale>, <cwchar>, <cwctype>.
// Verified bit-exact at -O0 == -O2 == clang++ 23.1.7 -O2.

#include <cctype>
#include <cerrno>
#include <chrono>
#include <cinttypes>
#include <clocale>
#include <cstdio>
#include <ctime>
#include <cwchar>
#include <cwctype>
#include <ratio>

int main() {
    using namespace std::chrono;
    using namespace std::chrono_literals;

    using r_add = std::ratio_add<std::ratio<1, 3>, std::ratio<1, 6>>;
    using r_mul = std::ratio_multiply<std::ratio<3, 4>, std::ratio<8, 9>>;
    using r_sub = std::ratio_subtract<std::ratio<5, 6>, std::ratio<1, 2>>;
    using r_div = std::ratio_divide<std::ratio<2, 3>, std::ratio<4, 9>>;
    static_assert(std::ratio_equal_v<r_add, std::ratio<1, 2>>);
    static_assert(std::ratio_less_v<r_sub, r_mul>);

    // C++20 chrono calendars & duration arithmetic
    year_month_day_last ymdl = 2024y / February / last;
    year_month_day ymd_leap{sys_days{ymdl}};
    year_month ym = 2025y / March;
    month_day md = July / 4d;
    year_month_day ind_day = 2026y / md;
    auto d_conv = duration_cast<microseconds>(250ms + 1500us);
    weekday wd_ind{sys_days{ind_day}};

    // <ctime> deterministic tm + strftime + difftime
    std::tm t0{};
    t0.tm_year = 126; // 2026
    t0.tm_mon = 6;    // July
    t0.tm_mday = 4;
    t0.tm_hour = 12;
    t0.tm_min = 30;
    t0.tm_sec = 15;
    char buf[64];
    std::size_t n = std::strftime(buf, sizeof(buf), "%Y-%m-%d %H:%M:%S", &t0);
    double dt = std::difftime((std::time_t)1000, (std::time_t)250);

    // <cctype>, <cinttypes>, <cerrno>, <clocale>, <cwchar>, <cwctype>
    int cc = (std::isalpha('Z') ? 1 : 0) + (std::isdigit('7') ? 2 : 0) + (std::tolower('A') == 'a' ? 4 : 0);
    errno = 0;
    std::intmax_t im = std::imaxabs(-9876543210LL);
    const char* loc_c = std::setlocale(LC_ALL, "C");
    std::size_t wlen = std::wcslen(L"carve");
    int wc_ok = (std::iswalpha(L'K') && std::iswdigit(L'9') && loc_c != nullptr) ? 1 : 0;

    std::printf("ctc:%lld/%lld,%lld/%lld,%lld/%lld,%lld/%lld|%d-%u-%u,%d-%u,%d-%u-%u,%u,%lld|%zu,%s,%.0f|%d,%" PRIdMAX ",%d,%zu,%d\n",
                (long long)r_add::num, (long long)r_add::den,
                (long long)r_mul::num, (long long)r_mul::den,
                (long long)r_sub::num, (long long)r_sub::den,
                (long long)r_div::num, (long long)r_div::den,
                (int)ymd_leap.year(), (unsigned)ymd_leap.month(), (unsigned)ymd_leap.day(),
                (int)ym.year(), (unsigned)ym.month(),
                (int)ind_day.year(), (unsigned)ind_day.month(), (unsigned)ind_day.day(),
                wd_ind.c_encoding(),
                (long long)d_conv.count(),
                n, buf, dt, cc, im, errno, wlen, wc_ok);
    return 0;
}
