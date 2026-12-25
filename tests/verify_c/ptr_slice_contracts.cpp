// C++26 P2900R14 Pointer-Arithmetic & Slice-Length Contract Verification (`--verify-c`)
// Exercises Z3 QF_ABV pointer-slice modeling:
//   - Positive PROVED cases: guarded null + slice length `p[i]`, `*(p + i)`, derived `q = p + off`,
//     bounded loop slice scan, and in-bounds slice write + read roundtrip with postcondition!
//   - Negative REFUTED fail-closed cases: missing `p != nullptr` (`ub_null_deref`), negative offset
//     `p[i]` (`ub_array_oob`), and off-by-one `*(p + n)` (`ub_array_oob`)!

// Positive 1: Guarded pointer-offset indexing `p[i]` and `*(p + i)`
int slice_get_ok(const int *p, int n, int i)
    pre(p != nullptr && n > 0 && i >= 0 && i < n)
{
    int a = p[i];
    int b = *(p + i);
    return a == b ? 1 : 0;
}

// Positive 2: Derived pointer arithmetic `q = p + off` + dereference within `[0, n)`
int slice_tail_last_ok(const int *p, int n)
    pre(p != nullptr && n >= 2 && n <= 8)
{
    const int *q = p + (n - 1);
    int v = *q;
    return v >= 0 ? 1 : 0;
}

// Positive 3: Bounded loop slice write + read roundtrip with C++26 `post(...)` proof!
int slice_write_read_ok(int *p, int n)
    pre(p != nullptr && n >= 2 && n <= 8)
    post(r: r == 42)
{
    p[0] = 20;
    *(p + 1) = 22;
    return p[0] + p[1];
}

// Positive 4: Runtime null guard satisfies null safety even without `p != nullptr` in `pre`!
int slice_runtime_null_guard_ok(const int *p, int n)
    pre(n > 0 && n <= 8)
{
    if (!p) return -1;
    int v = p[0];
    return v == v ? 0 : 1;
}

// Negative 1: Missing `p != nullptr` check -> MUST refute with `ub_null_deref`!
int slice_missing_null_bad(const int *p, int n)
    pre(n > 0 && n <= 8)
{
    return p[0];
}

// Negative 2: Negative offset allowed (`i < n` without `i >= 0`) -> MUST refute with `ub_array_oob`!
int slice_neg_offset_bad(const int *p, int n, int i)
    pre(p != nullptr && n > 0 && i < n)
{
    return p[i];
}

// Negative 3: Off-by-one pointer arithmetic dereference `*(p + n)` -> MUST refute with `ub_array_oob`!
int slice_oob_ptr_arith_bad(const int *p, int n)
    pre(p != nullptr && n > 0 && n <= 8)
{
    const int *q = p + n;
    return *q;
}

// Negative 4 (A-08): Branch-join pointer provenance mismatch (`r` conditionally reassigned to distinct base `q`)
// -> MUST fail closed (`UNSUPPORTED`), NEVER silently keep `p`'s old base/length (`n >= 4`) to mask OOB on `q` (`m >= 1`)!
int slice_branch_base_mismatch_fail_closed(const int *p, int n, const int *q, int m, int cond)
    pre(p != nullptr && n >= 4 && q != nullptr && m >= 1)
{
    const int *r = p;
    if (cond) {
        r = q;
    }
    return r[3];
}
