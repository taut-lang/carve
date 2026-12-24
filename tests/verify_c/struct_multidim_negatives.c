// Negative fail-closed `--verify-c` controls for struct fields & 2D multi-dimensional arrays

struct Box {
    int vals[4];
    int tag;
};

// Negative 1: 2D array row out-of-bounds (`row <= 3` allows `mat[3][col]`!)
int buggy_mat_row_oob(int row, int col) {
    int mat[3][4] = {
        { 1, 2, 3, 4 },
        { 5, 6, 7, 8 },
        { 9, 10, 11, 12 }
    };
    if (row < 0 || row > 3 || col < 0 || col >= 4) return -1;
    return mat[row][col];
}

// Negative 2: 2D array column out-of-bounds (`col == 4` hits `mat[row][4]`!)
int buggy_mat_col_oob(int row, int col) {
    int mat[3][4] = {
        { 1, 2, 3, 4 },
        { 5, 6, 7, 8 },
        { 9, 10, 11, 12 }
    };
    if (row < 0 || row >= 3 || col < 0 || col > 4) return -1;
    return mat[row][col];
}

// Negative 3: Struct array-field out-of-bounds (`idx == 4` hits `b.vals[4]`!)
int buggy_struct_arr_oob(int idx) {
    struct Box b = { { 10, 20, 30, 40 }, 1 };
    if (idx < 0 || idx > 4) return 0;
    return b.vals[idx];
}

// Negative 4: Signed integer overflow inside struct field compound mutation
int buggy_struct_field_ovf(int a, int b) {
    struct Box box = { { a, b, 0, 0 }, a };
    box.tag += b;
    return box.tag;
}
