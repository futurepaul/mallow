/* Mallow standard library: pkg/base64 multi-tier zero-SIGILL C11 header. */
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

#define MW_BASE64_ERR UINT64_MAX

enum {
    MW_BASE64_TIER_SCALAR = 0,
    MW_BASE64_TIER_BASE   = 1,
    MW_BASE64_TIER_AVX2   = 2,
    MW_BASE64_TIER_AVX512 = 3,
    MW_BASE64_TIER_ARM64  = 4,
};

/* Dispatched entrypoints (CPUID + XGETBV(0) checked; never SIGILLs). */
extern uint64_t mw_base64_encode(const uint8_t *ptr_src, size_t len_src, uint8_t *ptr_dst, size_t len_dst);
extern uint64_t mw_base64_encode_tier(const uint8_t *ptr_src, size_t len_src, uint8_t *ptr_dst, size_t len_dst, uint32_t max_tier);
extern uint64_t mw_base64_decode(const uint8_t *ptr_src, size_t len_src, uint8_t *ptr_dst, size_t len_dst);
extern uint64_t mw_base64_decode_tier(const uint8_t *ptr_src, size_t len_src, uint8_t *ptr_dst, size_t len_dst, uint32_t max_tier);
extern uint32_t mw_base64_active_tier(void);
extern uint32_t mw_base64_hw_tier(void);
extern const char *mw_base64_tier_name(uint32_t tier);

static inline uint64_t mw_base64_encode_slice(mw_slice_u8_t src, mw_mut_slice_u8_t dst) {
    return mw_base64_encode(src.ptr, src.len, dst.ptr, dst.len);
}
static inline uint64_t mw_base64_decode_slice(mw_slice_u8_t src, mw_mut_slice_u8_t dst) {
    return mw_base64_decode(src.ptr, src.len, dst.ptr, dst.len);
}

/* Direct Lean-verified tier kernels (call only after checking CPUID/arch). */
#if defined(__x86_64__) || defined(_M_X64)
extern uint64_t mw_base64_encode_avx512(const uint8_t *ptr_src, size_t len_src, uint8_t *ptr_dst, size_t len_dst);
extern uint64_t mw_base64_decode_avx512(const uint8_t *ptr_src, size_t len_src, uint8_t *ptr_dst, size_t len_dst);
extern uint64_t mw_base64_encode_avx2(const uint8_t *ptr_src, size_t len_src, uint8_t *ptr_dst, size_t len_dst);
extern uint64_t mw_base64_decode_avx2(const uint8_t *ptr_src, size_t len_src, uint8_t *ptr_dst, size_t len_dst);
extern uint64_t mw_base64_encode_scalar(const uint8_t *ptr_src, size_t len_src, uint8_t *ptr_dst, size_t len_dst);
extern uint64_t mw_base64_decode_scalar(const uint8_t *ptr_src, size_t len_src, uint8_t *ptr_dst, size_t len_dst);
#elif defined(__aarch64__) || defined(_M_ARM64)
extern uint64_t mw_base64_encode_arm64(const uint8_t *ptr_src, size_t len_src, uint8_t *ptr_dst, size_t len_dst);
extern uint64_t mw_base64_decode_arm64(const uint8_t *ptr_src, size_t len_src, uint8_t *ptr_dst, size_t len_dst);
#endif

#undef MW_ABI_ASSERT
#ifdef __cplusplus
}
#endif
