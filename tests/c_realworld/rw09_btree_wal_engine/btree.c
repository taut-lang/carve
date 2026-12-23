// tests/c_realworld/rw09_btree_wal_engine/btree.c
#include "engine.h"
#include <string.h>

static int32_t alloc_node(BTree *t, int32_t is_leaf) {
    if (t->pool_used >= BTREE_MAX_NODES) return -1;
    int32_t id = t->pool_used++;
    memset(&t->pool[id], 0, sizeof(BTreeNode));
    t->pool[id].is_leaf = is_leaf;
    t->pool[id].next_leaf = -1;
    return id;
}

void rw09_btree_init(BTree *t) {
    memset(t, 0, sizeof(*t));
    t->root = alloc_node(t, 1);
    t->height = 1;
}

static int find_leaf(const BTree *t, int32_t key, int32_t *path, int32_t *path_idx, int32_t *depth_out) {
    int32_t cur = t->root;
    int32_t d = 0;
    while (!t->pool[cur].is_leaf) {
        const BTreeNode *n = &t->pool[cur];
        int32_t i = 0;
        while (i < n->count && key >= n->keys[i]) i++;
        if (path) path[d] = cur;
        if (path_idx) path_idx[d] = i;
        d++;
        cur = n->children[i];
    }
    if (depth_out) *depth_out = d;
    return cur;
}

int rw09_btree_get(const BTree *t, int32_t key, int64_t *out_val) {
    int32_t lid = find_leaf(t, key, NULL, NULL, NULL);
    const BTreeNode *leaf = &t->pool[lid];
    int32_t lo = 0, hi = leaf->count - 1;
    while (lo <= hi) {
        int32_t mid = lo + (hi - lo) / 2;
        if (leaf->keys[mid] == key) {
            if (out_val) *out_val = leaf->vals[mid];
            return 1;
        }
        if (leaf->keys[mid] < key) lo = mid + 1;
        else hi = mid - 1;
    }
    return 0;
}

static int insert_into_parent(BTree *t, const int32_t *path, int32_t depth, int32_t left_id, int32_t sep_key, int32_t right_id) {
    if (depth == 0) {
        int32_t new_root = alloc_node(t, 0);
        if (new_root < 0) return -1;
        t->pool[new_root].count = 1;
        t->pool[new_root].keys[0] = sep_key;
        t->pool[new_root].children[0] = left_id;
        t->pool[new_root].children[1] = right_id;
        t->root = new_root;
        t->height += 1;
        return 0;
    }
    int32_t pid = path[depth - 1];
    BTreeNode *p = &t->pool[pid];
    int32_t pos = 0;
    while (pos < p->count && p->keys[pos] < sep_key) pos++;
    for (int32_t i = p->count; i > pos; --i) {
        p->keys[i] = p->keys[i - 1];
        p->children[i + 1] = p->children[i];
    }
    p->keys[pos] = sep_key;
    p->children[pos + 1] = right_id;
    p->count += 1;

    if (p->count <= BTREE_MAX_KEYS) return 0;

    int32_t new_int = alloc_node(t, 0);
    if (new_int < 0) return -1;
    t->splits += 1;
    int32_t mid = p->count / 2;
    int32_t up_key = p->keys[mid];
    BTreeNode *rn = &t->pool[new_int];
    int32_t rcount = p->count - mid - 1;
    for (int32_t i = 0; i < rcount; ++i) {
        rn->keys[i] = p->keys[mid + 1 + i];
        rn->children[i] = p->children[mid + 1 + i];
    }
    rn->children[rcount] = p->children[p->count];
    rn->count = rcount;
    p->count = mid;
    return insert_into_parent(t, path, depth - 1, pid, up_key, new_int);
}

int rw09_btree_put(BTree *t, int32_t key, int64_t val) {
    int32_t path[16];
    int32_t depth = 0;
    int32_t lid = find_leaf(t, key, path, NULL, &depth);
    BTreeNode *leaf = &t->pool[lid];

    int32_t pos = 0;
    while (pos < leaf->count && leaf->keys[pos] < key) pos++;
    if (pos < leaf->count && leaf->keys[pos] == key) {
        leaf->vals[pos] = val;
        t->updates += 1;
        return 0;
    }

    for (int32_t i = leaf->count; i > pos; --i) {
        leaf->keys[i] = leaf->keys[i - 1];
        leaf->vals[i] = leaf->vals[i - 1];
    }
    leaf->keys[pos] = key;
    leaf->vals[pos] = val;
    leaf->count += 1;
    t->total_keys += 1;

    if (leaf->count <= BTREE_MAX_KEYS) return 0;

    int32_t new_leaf = alloc_node(t, 1);
    if (new_leaf < 0) return -1;
    t->splits += 1;
    int32_t split = leaf->count / 2;
    BTreeNode *rl = &t->pool[new_leaf];
    int32_t rcount = leaf->count - split;
    for (int32_t i = 0; i < rcount; ++i) {
        rl->keys[i] = leaf->keys[split + i];
        rl->vals[i] = leaf->vals[split + i];
    }
    rl->count = rcount;
    rl->next_leaf = leaf->next_leaf;
    leaf->count = split;
    leaf->next_leaf = new_leaf;
    return insert_into_parent(t, path, depth, lid, rl->keys[0], new_leaf);
}

int rw09_btree_del(BTree *t, int32_t key) {
    int32_t lid = find_leaf(t, key, NULL, NULL, NULL);
    BTreeNode *leaf = &t->pool[lid];
    int32_t pos = 0;
    while (pos < leaf->count && leaf->keys[pos] < key) pos++;
    if (pos >= leaf->count || leaf->keys[pos] != key) return 0;
    for (int32_t i = pos; i + 1 < leaf->count; ++i) {
        leaf->keys[i] = leaf->keys[i + 1];
        leaf->vals[i] = leaf->vals[i + 1];
    }
    leaf->count -= 1;
    t->total_keys -= 1;
    t->deletes += 1;
    return 1;
}

int rw09_btree_range_scan(const BTree *t, int32_t lo, int32_t hi, KeyPredFn cb, void *ctx) {
    int32_t lid = find_leaf(t, lo, NULL, NULL, NULL);
    int matched = 0;
    while (lid >= 0) {
        const BTreeNode *leaf = &t->pool[lid];
        for (int32_t i = 0; i < leaf->count; ++i) {
            if (leaf->keys[i] > hi) return matched;
            if (leaf->keys[i] >= lo) {
                matched += cb(leaf->keys[i], leaf->vals[i], ctx);
            }
        }
        lid = leaf->next_leaf;
    }
    return matched;
}

uint32_t rw09_btree_checksum(const BTree *t) {
    int32_t cur = t->root;
    while (!t->pool[cur].is_leaf) cur = t->pool[cur].children[0];
    uint32_t h = 2166136261u;
    while (cur >= 0) {
        const BTreeNode *leaf = &t->pool[cur];
        for (int32_t i = 0; i < leaf->count; ++i) {
            uint8_t buf[12];
            memcpy(buf, &leaf->keys[i], 4);
            memcpy(buf + 4, &leaf->vals[i], 8);
            h ^= rw09_crc32c(buf, 12);
            h *= 16777619u;
        }
        cur = leaf->next_leaf;
    }
    return h;
}

int rw09_btree_verify_invariants(const BTree *t) {
    int32_t cur = t->root;
    while (!t->pool[cur].is_leaf) cur = t->pool[cur].children[0];
    int has_prev = 0;
    int32_t prev_key = 0;
    int32_t seen = 0;
    while (cur >= 0) {
        const BTreeNode *leaf = &t->pool[cur];
        if (!leaf->is_leaf) return 0;
        for (int32_t i = 0; i < leaf->count; ++i) {
            if (has_prev && leaf->keys[i] <= prev_key) return 0;
            prev_key = leaf->keys[i];
            has_prev = 1;
            seen += 1;
        }
        cur = leaf->next_leaf;
    }
    return seen == t->total_keys;
}
