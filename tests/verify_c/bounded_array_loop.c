#include <stdint.h>

// Safe bounded array lookup with explicit index guard (PROVED UB-free + OOB-free)
int safe_lut_lookup(int idx) {
    int lut[4] = { 10, 20, 30, 40 };
    if (idx < 0 || idx >= 4) return -1;
    return lut[idx];
}

// Safe bounded array mutation + constant-trip loop sum (PROVED UB-free + OOB-free + contract!)
int safe_prefix_sum4(int seed) {
    if (seed < 0 || seed > 100) return 0;
    int arr[4] = { 0, 0, 0, 0 };
    for (int i = 0; i < 4; ++i) {
        arr[i] = seed + i;
    }
    int sum = 0;
    for (int j = 0; j < 4; ++j) {
        sum += arr[j];
    }
    return sum;
}

// Safe bounded while loop with early break (PROVED UB-free + termination!)
int safe_find_first_ge(int target) {
    int data[5] = { 2, 5, 9, 14, 20 };
    int idx = 0;
    int found = -1;
    while (idx < 5) {
        if (data[idx] >= target) {
            found = idx;
            break;
        }
        ++idx;
    }
    return found;
}

// Structured switch with fallthrough and break (PROVED UB-free + contract!)
int classify_tier(int code) {
    int out = 0;
    switch (code) {
        case 1:
        case 2:
            out = 10;
            break;
        case 3:
            out = 30;
            break;
        default:
            out = -1;
            break;
    }
    return out;
}

// Safe compound division and shift assignment with guards (PROVED UB-free!)
unsigned int safe_compound_ops(unsigned int x, unsigned int d, unsigned int sh) {
    if (d == 0u || sh >= 32u) return 0u;
    x /= d;
    x >>= sh;
    return x;
}
