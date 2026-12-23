// Positive pre-optimization `--verify-c` suite: struct fields, nested structs,
// fixed-size arrays inside structs, and 2D multi-dimensional local arrays (all PROVED!)

struct Point {
    int x;
    int y;
};

struct Rect {
    struct Point origin;
    int dims[2];
};

// 1. Struct field initialization, mutation & overflow-free Manhattan distance
int safe_point_manhattan(int dx, int dy) {
    if (dx < -1000 || dx > 1000 || dy < -1000 || dy > 1000) return 0;
    struct Point p = { dx, dy };
    int ax = p.x < 0 ? -p.x : p.x;
    int ay = p.y < 0 ? -p.y : p.y;
    return ax + ay;
}

// 2. Nested struct + array field bounds-checked access & mutation
int safe_rect_perimeter(int x, int y, int w, int h) {
    if (x < 0 || x > 100 || y < 0 || y > 100) return 0;
    if (w < 1 || w > 500 || h < 1 || h > 500) return 0;
    struct Rect r = { { x, y }, { w, h } };
    r.origin.x += 1;
    return 2 * (r.dims[0] + r.dims[1]);
}

// 3. Multi-dimensional 2D array `mat[3][4]` guarded lookup
int safe_mat_get(int row, int col) {
    int mat[3][4] = {
        { 1, 2, 3, 4 },
        { 5, 6, 7, 8 },
        { 9, 10, 11, 12 }
    };
    if (row < 0 || row >= 3 || col < 0 || col >= 4) return -1;
    return mat[row][col];
}

// 4. Multi-dimensional 2D array mutation + nested bounded loop trace sum
int safe_mat3_trace(int seed) {
    if (seed < 0 || seed > 100) return 0;
    int m[3][3] = {
        { 0, 0, 0 },
        { 0, 0, 0 },
        { 0, 0, 0 }
    };
    for (int i = 0; i < 3; ++i) {
        m[i][i] = seed + i;
    }
    int trace = 0;
    for (int k = 0; k < 3; ++k) {
        trace += m[k][k];
    }
    return trace;
}
