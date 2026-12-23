// tests/c_realworld/rw09_btree_wal_engine/wal_codec.c
#include "engine.h"
#include <string.h>

#define WAL_MAGIC 0x57414C39u

static uint32_t crc32c_table[256];
static int crc32c_inited = 0;

static void init_crc32c_table(void) {
    if (crc32c_inited) return;
    for (uint32_t i = 0; i < 256; ++i) {
        uint32_t c = i;
        for (int b = 0; b < 8; ++b) {
            if (c & 1u) {
                c = (c >> 1) ^ 0x82F63B78u;
            } else {
                c >>= 1;
            }
        }
        crc32c_table[i] = c;
    }
    crc32c_inited = 1;
}

uint32_t rw09_crc32c(const uint8_t *data, size_t len) {
    init_crc32c_table();
    uint32_t crc = 0xFFFFFFFFu;
    for (size_t i = 0; i < len; ++i) {
        crc = crc32c_table[(crc ^ data[i]) & 0xFFu] ^ (crc >> 8);
    }
    return crc ^ 0xFFFFFFFFu;
}

static uint64_t zigzag_enc(int64_t v) {
    return ((uint64_t)v << 1) ^ (uint64_t)(v >> 63);
}

static int64_t zigzag_dec(uint64_t u) {
    return (int64_t)((u >> 1) ^ (uint64_t)(-(int64_t)(u & 1u)));
}

size_t rw09_varint_encode(uint64_t v, uint8_t *out) {
    size_t n = 0;
    while (v >= 0x80u) {
        out[n++] = (uint8_t)((v & 0x7Fu) | 0x80u);
        v >>= 7;
    }
    out[n++] = (uint8_t)v;
    return n;
}

size_t rw09_varint_decode(const uint8_t *in, size_t avail, uint64_t *out) {
    uint64_t acc = 0;
    unsigned shift = 0;
    for (size_t i = 0; i < avail && i < 10; ++i) {
        uint8_t b = in[i];
        acc |= (uint64_t)(b & 0x7Fu) << shift;
        if ((b & 0x80u) == 0) {
            *out = acc;
            return i + 1;
        }
        shift += 7;
    }
    return 0;
}

void rw09_wal_init(WalLog *wal) {
    memset(wal, 0, sizeof(*wal));
    wal->next_lsn = 1;
}

static int wal_append_frame(WalLog *wal, WalOpKind op, const uint8_t *payload, size_t plen) {
    if (wal->len + sizeof(WalFrameHeader) + plen > WAL_BUF_CAP) return -1;
    WalFrameHeader hdr = {
        .magic = WAL_MAGIC,
        .op = (uint32_t)op,
        .flags = 1u,
        .payload_len = (uint32_t)plen,
        .lsn = wal->next_lsn++,
        .crc32c = rw09_crc32c(payload, plen)
    };
    memcpy(wal->buf + wal->len, &hdr, sizeof(hdr));
    wal->len += sizeof(hdr);
    if (plen > 0) {
        memcpy(wal->buf + wal->len, payload, plen);
        wal->len += plen;
    }
    wal->frames_written += 1;
    return 0;
}

int rw09_wal_append_put(WalLog *wal, int32_t key, int64_t val) {
    uint8_t tmp[24];
    size_t n = rw09_varint_encode(zigzag_enc((int64_t)key), tmp);
    n += rw09_varint_encode(zigzag_enc(val), tmp + n);
    return wal_append_frame(wal, WAL_OP_PUT, tmp, n);
}

int rw09_wal_append_del(WalLog *wal, int32_t key) {
    uint8_t tmp[12];
    size_t n = rw09_varint_encode(zigzag_enc((int64_t)key), tmp);
    return wal_append_frame(wal, WAL_OP_DEL, tmp, n);
}

int rw09_wal_append_ckpt(WalLog *wal, uint32_t tree_hash) {
    uint8_t tmp[8];
    size_t n = rw09_varint_encode((uint64_t)tree_hash, tmp);
    return wal_append_frame(wal, WAL_OP_CKPT, tmp, n);
}

int rw09_wal_replay(const WalLog *wal, BTree *dst, uint32_t *out_applied, uint32_t *out_bad_crc) {
    size_t off = 0;
    uint32_t applied = 0;
    uint32_t bad_crc = 0;
    uint64_t prev_lsn = 0;
    while (off + sizeof(WalFrameHeader) <= wal->len) {
        WalFrameHeader hdr;
        memcpy(&hdr, wal->buf + off, sizeof(hdr));
        off += sizeof(hdr);
        if (hdr.magic != WAL_MAGIC || off + hdr.payload_len > wal->len || hdr.lsn <= prev_lsn) {
            return -1;
        }
        const uint8_t *p = wal->buf + off;
        off += hdr.payload_len;
        prev_lsn = hdr.lsn;
        if (rw09_crc32c(p, hdr.payload_len) != hdr.crc32c) {
            bad_crc += 1;
            continue;
        }
        if (hdr.op == WAL_OP_PUT) {
            uint64_t zk = 0, zv = 0;
            size_t c1 = rw09_varint_decode(p, hdr.payload_len, &zk);
            if (c1 == 0) return -2;
            size_t c2 = rw09_varint_decode(p + c1, hdr.payload_len - c1, &zv);
            if (c2 == 0) return -2;
            if (rw09_btree_put(dst, (int32_t)zigzag_dec(zk), zigzag_dec(zv)) != 0) return -3;
            applied += 1;
        } else if (hdr.op == WAL_OP_DEL) {
            uint64_t zk = 0;
            size_t c1 = rw09_varint_decode(p, hdr.payload_len, &zk);
            if (c1 == 0) return -2;
            rw09_btree_del(dst, (int32_t)zigzag_dec(zk));
            applied += 1;
        } else if (hdr.op == WAL_OP_CKPT) {
            applied += 1;
        }
    }
    if (out_applied) *out_applied = applied;
    if (out_bad_crc) *out_bad_crc = bad_crc;
    return 0;
}
