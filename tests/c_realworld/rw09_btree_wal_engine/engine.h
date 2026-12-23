// tests/c_realworld/rw09_btree_wal_engine/engine.h
// Multi-TU ISO C17 B+Tree + Write-Ahead Log (WAL) + CRC32C Storage Engine
#ifndef RW09_ENGINE_H
#define RW09_ENGINE_H

#include <stddef.h>
#include <stdint.h>

#define BTREE_ORDER 6
#define BTREE_MAX_KEYS (BTREE_ORDER - 1)
#define BTREE_MIN_KEYS (BTREE_ORDER / 2)
#define BTREE_MAX_NODES 256
#define WAL_BUF_CAP 16384

typedef enum {
    WAL_OP_PUT = 1,
    WAL_OP_DEL = 2,
    WAL_OP_CKPT = 3
} WalOpKind;

typedef struct {
    uint32_t magic;
    uint32_t op : 4;
    uint32_t flags : 4;
    uint32_t payload_len : 24;
    uint64_t lsn;
    uint32_t crc32c;
} WalFrameHeader;

_Static_assert(sizeof(WalFrameHeader) == 24, "WalFrameHeader layout must be 24 bytes");

typedef struct {
    uint8_t buf[WAL_BUF_CAP];
    size_t len;
    uint64_t next_lsn;
    uint32_t frames_written;
} WalLog;

typedef struct {
    int32_t is_leaf;
    int32_t count;
    int32_t next_leaf;
    int32_t keys[BTREE_ORDER];
    int64_t vals[BTREE_ORDER];
    int32_t children[BTREE_ORDER + 1];
} BTreeNode;

typedef struct {
    BTreeNode pool[BTREE_MAX_NODES];
    int32_t pool_used;
    int32_t root;
    int32_t height;
    int32_t total_keys;
    uint32_t splits;
    uint32_t updates;
    uint32_t deletes;
} BTree;

typedef int (*KeyPredFn)(int32_t key, int64_t val, void *ctx);

// wal_codec.c
uint32_t rw09_crc32c(const uint8_t *data, size_t len);
size_t rw09_varint_encode(uint64_t v, uint8_t *out);
size_t rw09_varint_decode(const uint8_t *in, size_t avail, uint64_t *out);
void rw09_wal_init(WalLog *wal);
int rw09_wal_append_put(WalLog *wal, int32_t key, int64_t val);
int rw09_wal_append_del(WalLog *wal, int32_t key);
int rw09_wal_append_ckpt(WalLog *wal, uint32_t tree_hash);
int rw09_wal_replay(const WalLog *wal, BTree *dst, uint32_t *out_applied, uint32_t *out_bad_crc);

// btree.c
void rw09_btree_init(BTree *t);
int rw09_btree_put(BTree *t, int32_t key, int64_t val);
int rw09_btree_get(const BTree *t, int32_t key, int64_t *out_val);
int rw09_btree_del(BTree *t, int32_t key);
int rw09_btree_range_scan(const BTree *t, int32_t lo, int32_t hi, KeyPredFn cb, void *ctx);
uint32_t rw09_btree_checksum(const BTree *t);
int rw09_btree_verify_invariants(const BTree *t);

#endif
