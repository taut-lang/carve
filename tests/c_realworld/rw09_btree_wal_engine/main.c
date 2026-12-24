// tests/c_realworld/rw09_btree_wal_engine/main.c
#include "engine.h"
#include <stdio.h>

typedef struct {
    int64_t sum_vals;
    int32_t count;
} ScanAcc;

static int acc_even_vals(int32_t key, int64_t val, void *ctx) {
    ScanAcc *a = (ScanAcc *)ctx;
    if ((key & 1) == 0) {
        a->sum_vals += val;
        a->count += 1;
        return 1;
    }
    return 0;
}

int main(void) {
    BTree primary;
    WalLog wal;
    rw09_btree_init(&primary);
    rw09_wal_init(&wal);

    // Deterministic LCG workload: 180 inserts, 35 updates, 25 deletes
    uint32_t rng = 0x13579BDFu;
    for (int i = 0; i < 180; ++i) {
        rng = rng * 1664525u + 1013904223u;
        int32_t k = (int32_t)((rng >> 8) % 500u) - 100;
        int64_t v = (int64_t)k * 37 - (int64_t)i * 11;
        if (rw09_btree_put(&primary, k, v) != 0) return 2;
        if (rw09_wal_append_put(&wal, k, v) != 0) return 3;
    }
    for (int i = 0; i < 25; ++i) {
        int32_t dk = -80 + i * 17;
        rw09_btree_del(&primary, dk);
        if (rw09_wal_append_del(&wal, dk) != 0) return 4;
    }
    uint32_t h_primary = rw09_btree_checksum(&primary);
    if (rw09_wal_append_ckpt(&wal, h_primary) != 0) return 5;

    // Replay clean WAL into a fresh B+Tree and verify exact checksum match
    BTree recovered;
    rw09_btree_init(&recovered);
    uint32_t applied = 0, bad_crc = 0;
    if (rw09_wal_replay(&wal, &recovered, &applied, &bad_crc) != 0) return 6;
    uint32_t h_rec = rw09_btree_checksum(&recovered);

    // Inject 1-bit corruption in a WAL payload byte and verify CRC32C catches it
    WalLog corrupt = wal;
    corrupt.buf[sizeof(WalFrameHeader) + 1] ^= 0x40u;
    BTree partial;
    rw09_btree_init(&partial);
    uint32_t c_applied = 0, c_bad = 0;
    if (rw09_wal_replay(&corrupt, &partial, &c_applied, &c_bad) != 0) return 7;

    ScanAcc acc = { .sum_vals = 0, .count = 0 };
    int matched = rw09_btree_range_scan(&recovered, -50, 200, acc_even_vals, &acc);

    int64_t probe_val = 0;
    int probe_hit = rw09_btree_get(&recovered, 42, &probe_val);
    int inv_ok = rw09_btree_verify_invariants(&primary) && rw09_btree_verify_invariants(&recovered);

    printf(
        "rw09_c:keys=%d,h=%d,sp=%u,eq=%d,crc=%08x,wal=%u/%u,corrupt=%u,scan=%d/%lld,probe=%d:%lld,inv=%d\n",
        recovered.total_keys,
        recovered.height,
        primary.splits,
        (h_primary == h_rec) ? 1 : 0,
        h_rec,
        applied,
        bad_crc,
        c_bad,
        matched,
        (long long)acc.sum_vals,
        probe_hit,
        (long long)probe_val,
        inv_ok
    );
    return (inv_ok && h_primary == h_rec && bad_crc == 0 && c_bad == 1) ? 0 : 1;
}
