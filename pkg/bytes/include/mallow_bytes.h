/* Mallow standard library: pkg/bytes multi-tier zero-SIGILL C11 header. */
#pragma once
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

#ifdef __cplusplus
extern "C" {
#define MW_ABI_ASSERT static_assert
#elif __STDC_VERSION__ >= 201112L
#define MW_ABI_ASSERT _Static_assert
#else
#define MW_ABI_ASSERT __extension__ _Static_assert
#endif
MW_ABI_ASSERT(sizeof(void *) == 8, "Mallow requires 64-bit pointers");

#ifndef MW_DEFINED_slice_u8
#define MW_DEFINED_slice_u8
typedef struct { const uint8_t *ptr; size_t len; } mw_slice_u8_t;
typedef struct { uint8_t *ptr; size_t len; } mw_mut_slice_u8_t;
#endif

enum {
    MW_BYTES_TIER_SCALAR = 0,
    MW_BYTES_TIER_BASE   = 1,
    MW_BYTES_TIER_AVX2   = 2,
    MW_BYTES_TIER_AVX512 = 3,
    MW_BYTES_TIER_ARM64  = 4,
};

/* Dispatched entrypoints (CPUID + XGETBV(0) checked; never SIGILLs). */
extern void mw_add_bytes(uint8_t *ptr_dst, size_t len_dst, const uint8_t *ptr_src, size_t len_src);
extern void mw_add_bytes_tier(uint8_t *ptr_dst, size_t len_dst, const uint8_t *ptr_src, size_t len_src, uint32_t max_tier);
extern uint32_t mw_bytes_active_tier(void);
extern uint32_t mw_bytes_hw_tier(void);
extern const char *mw_bytes_tier_name(uint32_t tier);

static inline void mw_add_bytes_slice(mw_mut_slice_u8_t dst, mw_slice_u8_t src) {
    mw_add_bytes(dst.ptr, dst.len, src.ptr, src.len);
}

/* Direct Lean-verified tier kernels (call only after checking CPUID/arch). */
#if defined(__x86_64__) || defined(_M_X64)
extern void mw_add_bytes_avx512(uint8_t *ptr_dst, size_t len_dst, const uint8_t *ptr_src, size_t len_src);
extern void mw_add_bytes_avx2(uint8_t *ptr_dst, size_t len_dst, const uint8_t *ptr_src, size_t len_src);
extern void mw_add_bytes_base(uint8_t *ptr_dst, size_t len_dst, const uint8_t *ptr_src, size_t len_src);
#elif defined(__aarch64__) || defined(_M_ARM64)
extern void mw_add_bytes_arm64(uint8_t *ptr_dst, size_t len_dst, const uint8_t *ptr_src, size_t len_src);
#endif

#undef MW_ABI_ASSERT
#ifdef __cplusplus
}
#endif
