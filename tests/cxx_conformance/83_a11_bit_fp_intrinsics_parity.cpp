// tests/cxx_conformance/83_a11_bit_fp_intrinsics_parity.cpp
// A-11 OPT-01 & OPT-02: C++23 `<bit>` & `<cmath>` Hardware Intrinsics + `constexpr` + Runtime Parity
// Covers 0, 1, 0x80000000, 0xFFFFFFFF, INT64_MIN, -1 across 8/16/32/64-bit widths.

#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>

static_assert(std::popcount(0u) == 0);
static_assert(std::popcount(0xFFFFFFFFu) == 32);
static_assert(std::popcount(0x8000000000000001ULL) == 2);
static_assert(std::countl_zero(uint8_t(0)) == 8);
static_assert(std::countl_zero(uint8_t(1)) == 7);
static_assert(std::countl_zero(uint16_t(0)) == 16);
static_assert(std::countl_zero(uint32_t(0)) == 32);
static_assert(std::countl_zero(uint32_t(0x80000000u)) == 0);
static_assert(std::countl_zero(uint64_t(0)) == 64);
static_assert(std::countl_zero(uint64_t(1)) == 63);
static_assert(std::countr_zero(uint8_t(0)) == 8);
static_assert(std::countr_zero(uint16_t(0)) == 16);
static_assert(std::countr_zero(uint32_t(0)) == 32);
static_assert(std::countr_zero(uint32_t(0x80000000u)) == 31);
static_assert(std::countr_zero(uint64_t(0)) == 64);
static_assert(std::countr_zero(uint64_t(0x8000000000000000ULL)) == 63);
static_assert(std::byteswap(uint16_t(0x1234u)) == uint16_t(0x3412u));
static_assert(std::byteswap(uint32_t(0x12345678u)) == 0x78563412u);
static_assert(std::byteswap(uint64_t(0x0102030405060708ULL)) == 0x0807060504030201ULL);
static_assert(std::rotl(uint32_t(0x80000001u), 1) == 0x00000003u);
static_assert(std::rotl(uint32_t(0x80000001u), -1) == 0xC0000000u);
static_assert(std::rotr(uint32_t(0x80000001u), 1) == 0xC0000000u);
static_assert(std::rotr(uint32_t(0x80000001u), -1) == 0x00000003u);
static_assert(std::rotl(uint8_t(0x81u), 1) == uint8_t(0x03u));
static_assert(std::rotr(uint16_t(0x0001u), 1) == uint16_t(0x8000u));

extern "C" {
__attribute__((noinline)) int hw_pop32(uint32_t x) { return std::popcount(x); }
__attribute__((noinline)) int hw_pop64(uint64_t x) { return std::popcount(x); }
__attribute__((noinline)) int hw_clz32(uint32_t x) { return std::countl_zero(x); }
__attribute__((noinline)) int hw_clz64(uint64_t x) { return std::countl_zero(x); }
__attribute__((noinline)) int hw_clz8(uint8_t x) { return std::countl_zero(x); }
__attribute__((noinline)) int hw_clz16(uint16_t x) { return std::countl_zero(x); }
__attribute__((noinline)) int hw_ctz32(uint32_t x) { return std::countr_zero(x); }
__attribute__((noinline)) int hw_ctz64(uint64_t x) { return std::countr_zero(x); }
__attribute__((noinline)) int hw_clzg99(uint32_t x) { return __builtin_clzg(x, 99); }
__attribute__((noinline)) int hw_ctzg77(uint64_t x) { return __builtin_ctzg(x, 77); }
__attribute__((noinline)) uint16_t hw_bswap16(uint16_t x) { return std::byteswap(x); }
__attribute__((noinline)) uint32_t hw_bswap32(uint32_t x) { return std::byteswap(x); }
__attribute__((noinline)) uint64_t hw_bswap64(uint64_t x) { return std::byteswap(x); }
__attribute__((noinline)) int16_t  hw_bswapi16(int16_t x) { return std::byteswap(x); }
__attribute__((noinline)) uint32_t hw_rotl32(uint32_t x, int s) { return std::rotl(x, s); }
__attribute__((noinline)) uint64_t hw_rotr64(uint64_t x, int s) { return std::rotr(x, s); }
__attribute__((noinline)) double hw_std_fma(double a, double b, double c) { return std::fma(a, b, c); }
__attribute__((noinline)) double hw_std_sqrt(double x) { return std::sqrt(x); }
__attribute__((noinline)) double hw_std_abs(double x) { return std::abs(x); }
}

int main() {
    uint64_t h = 14695981039346656037ULL;
    uint32_t u32s[6] = {0u, 1u, 0x80000000u, 0xFFFFFFFFu, 0x12345678u, 0x00FF0001u};
    for (int i = 0; i < 6; ++i) {
        uint32_t x = u32s[i];
        uint64_t vals[8] = {
            (uint64_t)hw_pop32(x), (uint64_t)hw_clz32(x), (uint64_t)hw_ctz32(x),
            (uint64_t)hw_clzg99(x), (uint64_t)hw_bswap32(x),
            (uint64_t)hw_rotl32(x, 1), (uint64_t)hw_rotl32(x, -1), (uint64_t)hw_rotl32(x, 32)
        };
        for (int j = 0; j < 8; ++j) h = (h ^ vals[j]) * 1099511628211ULL;
    }
    uint64_t u64s[6] = {
        0ULL, 1ULL, 0x80000000ULL, 0xFFFFFFFFULL,
        0x8000000000000000ULL, 0xFFFFFFFFFFFFFFFFULL
    };
    for (int i = 0; i < 6; ++i) {
        uint64_t x = u64s[i];
        uint64_t vals[7] = {
            (uint64_t)hw_pop64(x), (uint64_t)hw_clz64(x), (uint64_t)hw_ctz64(x),
            (uint64_t)hw_ctzg77(x), hw_bswap64(x), hw_rotr64(x, 1), hw_rotr64(x, -5)
        };
        for (int j = 0; j < 7; ++j) h = (h ^ vals[j]) * 1099511628211ULL;
    }
    uint64_t fb = 0, ab = 0;
    double fr = hw_std_fma(1.0 + 7.450580596923828e-9, 1.0 + 7.450580596923828e-9, -(1.0 + 1.4901161193847656e-8));
    double ar = hw_std_abs(-0.0);
    memcpy(&fb, &fr, 8);
    memcpy(&ab, &ar, 8);
    int ok = (hw_clz8(0) == 8) && (hw_clz16(0) == 16) && (hw_clz32(0) == 32) && (hw_clz64(0) == 64)
        && (hw_clzg99(0) == 99) && (hw_ctzg77(0) == 77)
        && (hw_bswap16(0x1234u) == 0x3412u) && (hw_bswapi16(int16_t(0x0180)) == int16_t(-32767))
        && (fb == 0x3c90000000000000ULL) && (ab == 0ULL) && (hw_std_sqrt(9.0) == 3.0);
    std::printf("opt02:h=%016llx,ok=%d\n", (unsigned long long)h, ok);
    return ok ? 0 : 1;
}
