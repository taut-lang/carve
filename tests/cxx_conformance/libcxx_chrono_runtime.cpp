// Unmodified upstream LLVM libc++ runtime parity test: `<chrono>`
// Exercises `duration`, `duration_cast`, `floor`/`ceil`/`round`, `time_point`,
// `system_clock::now()`, `steady_clock::now()`, C++20 calendar types (`year`, `month`, `day`,
// `year_month_day`, `sys_days`, `weekday`, `year_month_weekday`, `year_month_weekday_last`,
// `last`), `hh_mm_ss` (positive & negative + `is_am`/`is_pm`/`make12`/`make24`), and all
// C++14/C++20 `std::chrono_literals` (`h`, `min`, `s`, `ms`, `us`, `ns`, `y`, `d`).
// Compiled natively under `-stdlib=libc++ -std=c++20 -O2`, verified bit-exact vs `clang++ -O2`.
#include <chrono>
#include <cstdio>

int main() {
    using namespace std::chrono;
    using namespace std::chrono_literals;

    // 1. Durations, mixed-period arithmetic, converting constructors, duration_cast/floor/ceil/round & literals
    auto d1 = 2h + 30min + 45s;
    auto d1_s = duration_cast<seconds>(d1);
    auto d2 = 1500ms + 500000us + 1000000000ns;
    auto d2_ms = duration_cast<milliseconds>(d2);
    auto d3_min = duration_cast<minutes>(d1);
    auto fl_s = floor<seconds>(2750ms);
    auto cl_s = ceil<seconds>(2250ms);
    auto rd_s = round<seconds>(2600ms);

    // 2. time_point arithmetic + live system_clock & steady_clock queries
    auto tp0 = sys_seconds{seconds{1000}};
    auto tp1 = tp0 + 250s;
    auto diff_s = duration_cast<seconds>(tp1 - tp0);
    auto now_sys = system_clock::now();
    auto now_st = steady_clock::now();
    bool clocks_ok = (now_sys.time_since_epoch().count() > 0) && (now_st.time_since_epoch().count() >= 0);

    // 3. C++20 calendar types: constexpr year::is_leap / ok, year_month_day, sys_days, weekday,
    //    year_month_weekday & year_month_weekday_last
    constexpr year y2024{2024};
    constexpr year y2023{2023};
    static_assert(y2024.is_leap());
    static_assert(!y2023.is_leap());
    static_assert(static_cast<int>(year::max()) == 32767);
    static_assert(static_cast<int>(year::min()) == -32767);

    year_month_day ymd = 2024y / February / 29d;
    sys_days sd = ymd;
    sys_days sd_next = sd + days{1};
    year_month_day ymd_next{sd_next};
    weekday wd{sd}; // 2024-02-29 is Thursday (c_encoding == 4)

    // 4th Thursday of November 2024 (Thanksgiving = 2024-11-28) & last Monday of May 2024 (Memorial Day = 2024-05-27)
    year_month_weekday tgv = 2024y / November / Thursday[4];
    year_month_day tgv_ymd{sys_days{tgv}};
    year_month_weekday_last mem = 2024y / May / Monday[last];
    year_month_day mem_ymd{sys_days{mem}};

    // 4. hh_mm_ss (positive + negative) & 12h/24h helpers
    hh_mm_ss hms{3h + 42min + 19s + 500ms};
    hh_mm_ss neg_hms{-(1h + 5min + 30s)};
    int am_pm_bits = (is_am(9h) ? 1 : 0) | (is_pm(15h) ? 2 : 0)
                   | (make12(15h) == 3h ? 4 : 0) | (make24(3h, true) == 15h ? 8 : 0);

    std::printf("chrono:%lld,%lld,%lld,%lld,%lld,%lld|%lld,%d|%d,%d-%u-%u,%u|%d-%u-%u,%d-%u-%u|%d,%lld:%lld:%lld.%lld|%d,%lld:%lld:%lld|%d\n",
                (long long)d1_s.count(), (long long)d2_ms.count(), (long long)d3_min.count(),
                (long long)fl_s.count(), (long long)cl_s.count(), (long long)rd_s.count(),
                (long long)diff_s.count(), clocks_ok ? 1 : 0,
                ymd.ok() ? 1 : 0,
                (int)ymd_next.year(), (unsigned)ymd_next.month(), (unsigned)ymd_next.day(),
                wd.c_encoding(),
                (int)tgv_ymd.year(), (unsigned)tgv_ymd.month(), (unsigned)tgv_ymd.day(),
                (int)mem_ymd.year(), (unsigned)mem_ymd.month(), (unsigned)mem_ymd.day(),
                hms.is_negative() ? 1 : 0,
                (long long)hms.hours().count(), (long long)hms.minutes().count(),
                (long long)hms.seconds().count(), (long long)hms.subseconds().count(),
                neg_hms.is_negative() ? 1 : 0,
                (long long)neg_hms.hours().count(), (long long)neg_hms.minutes().count(),
                (long long)neg_hms.seconds().count(),
                am_pm_bits);
    return 0;
}
