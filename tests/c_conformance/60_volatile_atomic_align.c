// 60_volatile_atomic_align.c — Volatile Memory Semantics, Explicit Atomic Ordering & Alignment E2E
#include <stdio.h>
#include <stdint.h>
#include <stdalign.h>
#include <stdatomic.h>

struct MmioRegs {
    volatile unsigned reg;
    unsigned plain;
    unsigned bits : 5;
};

struct __attribute__((packed)) PackedWord {
    int val;
};

struct __attribute__((packed)) PackedMixed {
    unsigned char tag;
    int val;
};

volatile unsigned g_mmio_reg = 11;
_Alignas(32) int g_aligned32 = 42;
_Alignas(32) int g_bss_aligned32;
_Static_assert(_Alignof(int) == 4, "int align");

unsigned vol_read_twice(volatile unsigned *p) {
    unsigned a = *p;
    unsigned b = *p;
    return a + b;
}

void vol_write_twice(volatile unsigned *p) {
    *p = 1u;
    *p = 2u;
}

unsigned vol_struct_field(struct MmioRegs *s) {
    return s->reg + s->reg;
}

unsigned vol_struct_ptr(volatile struct MmioRegs *s) {
    return s->plain + s->plain;
}

unsigned vol_global_twice(void) {
    return g_mmio_reg + g_mmio_reg;
}

unsigned vol_array_twice(volatile unsigned *arr, int idx) {
    return arr[idx] + arr[idx];
}

void vol_compound_ops(volatile unsigned *p) {
    (*p)++;
    *p += 4u;
}

int atomic_explicit_ops(_Atomic int *p, _Atomic float *fp) {
    atomic_store_explicit(p, 10, memory_order_release);
    int r1 = atomic_load_explicit(p, memory_order_relaxed);
    int r2 = atomic_load_explicit(p, memory_order_acquire);
    int prev = atomic_fetch_add_explicit(p, 5, memory_order_acq_rel);
    int exp = 15;
    int ok = atomic_compare_exchange_strong_explicit(
        p, &exp, 30, memory_order_release, memory_order_acquire) ? 1 : 0;
    atomic_store_explicit(fp, 2.5f, memory_order_release);
    float fv = atomic_load_explicit(fp, memory_order_acquire);
    atomic_thread_fence(memory_order_seq_cst);
    return r1 + r2 + prev + atomic_load_explicit(p, memory_order_seq_cst) + ok + (int)(fv * 2.0f);
}

int read_packed_off0(struct PackedWord *p) {
    return p->val;
}

int *get_static_aligned32(void) {
    static _Alignas(32) int s_al32 = 99;
    return &s_al32;
}

int main(void) {
    volatile unsigned cell = 7u;
    unsigned r_ptr = vol_read_twice(&cell);
    vol_write_twice(&cell);
    unsigned after_wr = cell;
    vol_compound_ops(&cell);
    unsigned after_cmp = cell;

    struct MmioRegs regs = { 13u, 17u, 9u };
    unsigned r_sf = vol_struct_field(&regs);
    unsigned r_sp = vol_struct_ptr(&regs);
    unsigned r_gl = vol_global_twice();

    volatile unsigned arr[4] = { 3u, 5u, 19u, 23u };
    unsigned r_ar = vol_array_twice(arr, 2);

    _Atomic int ai = 0;
    _Atomic float af = 0.0f;
    int r_at = atomic_explicit_ops(&ai, &af);

    _Alignas(16) int local_al16 = 77;
    _Alignas(32) int local_al32 = 88;
    int *sp_al32 = get_static_aligned32();
    int al_ok = (((uintptr_t)&g_bss_aligned32 % 32u) == 0u)
             && (((uintptr_t)&g_aligned32 % 32u) == 0u)
             && (((uintptr_t)sp_al32 % 32u) == 0u)
             && (((uintptr_t)&local_al16 % 16u) == 0u)
             && (((uintptr_t)&local_al32 % 32u) == 0u)
             && (g_aligned32 == 42) && (*sp_al32 == 99)
             && (local_al16 == 77) && (local_al32 == 88);

    unsigned char raw[8] = { 0xFF, 0x78, 0x56, 0x34, 0x12, 0, 0, 0 };
    struct PackedWord *unaligned_p = (struct PackedWord *)(raw + 1);
    struct PackedMixed *pm = (struct PackedMixed *)raw;
    int pk_ok = (read_packed_off0(unaligned_p) == 0x12345678) && (pm->val == 0x12345678);

    printf("memsem:%u,%u,%u,%u,%u,%u,%u,%d,%d,%d\n",
           r_ptr, after_wr, after_cmp, r_sf, r_sp, r_gl, r_ar, r_at, al_ok, pk_ok);
    return (r_ptr == 14u && after_wr == 2u && after_cmp == 7u && r_sf == 26u
            && r_sp == 34u && r_gl == 22u && r_ar == 38u && r_at == 66
            && al_ok == 1 && pk_ok == 1) ? 0 : 1;
}
