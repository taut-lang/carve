// tests/cxx_conformance/libcxx_array_string_vector_runtime.cpp
// End-to-end unmodified upstream LLVM `libc++` C++23 runtime parity test covering:
//   1. `std::array<uint32_t, TOP_N>` with `TOP_N` in an anonymous namespace: copy-assignment,
//      value-init, and C++11 braced-init-list assignment (`a = {1,2,3,4,5}`, `a = {}`).
//   2. `std::string` move-assignment (`__move_assign`, SSO <-> heap, self-safe transitions).
//   3. `std::vector<Post>` with nested `std::string` + `std::vector<std::string>` across
//      repeated growth reallocations, copies, moves, and copy/move assignments (zero double-free).
//   4. Boundary tests for 64-bit SWAR unsigned-byte threshold scanning (`t in {0, 1, 127, 128, 254, 255}`,
//      lengths `0, 1, 7, 8, 9, 15, 16, 17, 63, 64, 65`) and aliased vs disjoint dot-product loops.

#include <array>
#include <cstdint>
#include <cstdio>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr size_t TOP_N = 5;

struct Rel {
    uint32_t id = 0;
    std::array<uint32_t, TOP_N> top{};
};

struct Post {
    std::string id;
    std::string title;
    std::vector<std::string> tags;
};

__attribute__((noinline)) uint64_t swar_scan_sum(const uint8_t* data, size_t n, uint8_t init_t) {
    uint8_t best = init_t;
    uint64_t acc = 0;
    for (size_t j = 0; j < n; ++j) {
        const uint8_t c = data[j];
        if (c > best) {
            acc = acc * 131 + static_cast<uint64_t>(c) + static_cast<uint64_t>(j) * 7;
            best = c;
        }
    }
    return acc ^ static_cast<uint64_t>(best);
}

__attribute__((noinline)) void dot_matmul(const double* a, const double* bt, double* c, int n) {
    for (int i = 0; i < n; ++i) {
        const double* ai = &a[static_cast<long>(i) * static_cast<long>(n)];
        double* ci = &c[static_cast<long>(i) * static_cast<long>(n)];
        for (int j = 0; j < n; ++j) {
            const double* bj = &bt[static_cast<long>(j) * static_cast<long>(n)];
            double s = 0.0;
            for (int k = 0; k < n; ++k) s += ai[k] * bj[k];
            ci[j] = s;
        }
    }
}

std::string make_str(const char* prefix, int n) {
    std::string s(prefix);
    s.append(std::to_string(n));
    return s;
}
}  // namespace

int main() {
    // 1. std::array<uint32_t, TOP_N> copy-assign + braced-init-list assign
    std::array<uint32_t, TOP_N> a = {10, 20, 30, 40, 50};
    Rel r;
    r.id = 99;
    r.top = a;
    a = {5, 4, 3, 2, 1};
    std::array<uint32_t, TOP_N> z = {7, 7, 7, 7, 7};
    z = {};
    uint32_t arr_chk = r.top[0] + r.top[4] + a[0] + a[4] + z[0] + z[4];

    // 2. std::string move-assign across SSO and long heap strings
    std::string s_short("hi");
    std::string s_long("this_is_a_very_long_heap_allocated_string_for_libcxx_move_assign_test");
    std::string s_dst("initial_long_destination_buffer_that_must_be_freed_cleanly_on_move");
    s_dst = std::move(s_long);
    size_t s1_len = s_dst.size();
    s_dst = std::move(s_short);
    size_t s2_len = s_dst.size();

    // 3. std::vector<Post> reallocations + copies + moves
    std::vector<Post> posts;
    for (int i = 0; i < 40; ++i) {
        Post p;
        p.id = make_str("post_identifier_long_string_", i);
        p.title = make_str("Title_number_with_extra_padding_for_heap_mode_", i * 3);
        p.tags.push_back(make_str("tag_alpha_", i % 7));
        p.tags.push_back(make_str("tag_beta_long_value_", i % 11));
        if ((i & 1) == 0) {
            posts.push_back(p);
        } else {
            posts.push_back(std::move(p));
        }
    }
    std::vector<Post> copy_posts = posts;
    posts[0] = copy_posts[39];
    posts[1] = std::move(copy_posts[38]);
    size_t vec_chk = posts.size() + posts[0].id.size() + posts[1].tags[1].size() + posts[39].title.size();

    // 4. SWAR threshold boundary tests across all boundary thresholds and lengths
    uint8_t buf[65];
    for (size_t i = 0; i < 65; ++i) {
        buf[i] = static_cast<uint8_t>((i * 37 + 13) & 0xFF);
    }
    buf[64] = 255;
    const size_t lens[] = {0, 1, 7, 8, 9, 15, 16, 17, 63, 64, 65};
    const uint8_t threshs[] = {0, 1, 126, 127, 128, 129, 254, 255};
    uint64_t swar_chk = 0;
    for (size_t li = 0; li < sizeof(lens) / sizeof(lens[0]); ++li) {
        for (size_t ti = 0; ti < sizeof(threshs) / sizeof(threshs[0]); ++ti) {
            swar_chk = (swar_chk * 31) ^ swar_scan_sum(buf, lens[li], threshs[ti]);
        }
    }

    // 5. Disjoint (4x unroll-and-jam fast path) and aliased (c == a scalar fallback) dot_matmul!
    double matA[25] = {
        0.5, 0.25, -0.5, 0.25, 0.5,
        0.25, -0.5, 0.5, 0.25, -0.25,
        -0.25, 0.5, 0.25, -0.5, 0.25,
        0.5, 0.25, -0.25, 0.5, 0.25,
        0.25, -0.25, 0.5, 0.25, 0.5,
    };
    double matC[25] = {};
    dot_matmul(matA, matA, matC, 5);
    double d_disjoint = matC[0] + matC[7] + matC[24];
    // Aliased call: c == a! Must take exact scalar fallback without corrupting rows!
    dot_matmul(matA, matA, matA, 5);
    double d_alias = matA[0] + matA[13] + matA[24];

    printf("libcxx_fix:arr=%u|str=%zu,%zu|vec=%zu|swar=%llu|dot=%.6f,%.6f\n",
           arr_chk, s1_len, s2_len, vec_chk,
           static_cast<unsigned long long>(swar_chk),
           d_disjoint, d_alias);
    return 0;
}
