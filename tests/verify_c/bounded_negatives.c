// Negative control 1: off-by-one array out-of-bounds read (`idx <= 4` allows `lut[4]`!)
int buggy_lut_off_by_one(int idx) {
    int lut[4] = { 10, 20, 30, 40 };
    if (idx < 0 || idx <= 4) {
        if (idx >= 0) return lut[idx];
    }
    return -1;
}

// Negative control 2: compound `/=` division by zero when `d == 0`
int buggy_compound_div(int x, int d) {
    x /= d;
    return x;
}

// Negative control 3: compound `<<=` out-of-range shift when `sh >= 32`
unsigned int buggy_compound_shift(unsigned int x, unsigned int sh) {
    x <<= sh;
    return x;
}

// Negative control 4: symbolic unbounded loop (MUST fail closed as UNKNOWN, NEVER PROVED!)
int unbounded_loop(int n) {
    int acc = 0;
    for (int i = 0; i < n; ++i) {
        if (acc < 1000) acc += 1;
    }
    return acc;
}
