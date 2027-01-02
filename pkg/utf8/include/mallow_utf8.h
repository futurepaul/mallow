/* Mallow standard library: pkg/utf8 multi-tier zero-SIGILL C11 header. */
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
    MW_UTF8_TIER_SCALAR = 0,
    MW_UTF8_TIER_BASE   = 1,
    MW_UTF8_TIER_AVX2   = 2,
    MW_UTF8_TIER_AVX512 = 3,
    MW_UTF8_TIER_ARM64  = 4,
};

/* Dispatched entrypoints (CPUID + XGETBV(0) checked; never SIGILLs). */
extern uint64_t mw_utf8_validate(const uint8_t *ptr_src, size_t len_src);
extern uint64_t mw_utf8_validate_tier(const uint8_t *ptr_src, size_t len_src, uint32_t max_tier);
extern uint64_t mw_utf8_validate_with_errors(const uint8_t *ptr_src, size_t len_src);
extern uint64_t mw_utf8_validate_with_errors_tier(const uint8_t *ptr_src, size_t len_src, uint32_t max_tier);
extern uint32_t mw_utf8_active_tier(void);
extern uint32_t mw_utf8_hw_tier(void);
extern const char *mw_utf8_tier_name(uint32_t tier);

static inline uint64_t mw_utf8_validate_slice(mw_slice_u8_t src) {
    return mw_utf8_validate(src.ptr, src.len);
}
static inline uint64_t mw_utf8_validate_with_errors_slice(mw_slice_u8_t src) {
    return mw_utf8_validate_with_errors(src.ptr, src.len);
}

/* Direct Lean-verified tier kernels (call only after checking CPUID/arch). */
#if defined(__x86_64__) || defined(_M_X64)
extern uint64_t mw_utf8_validate_avx512(const uint8_t *ptr_src, size_t len_src);
extern uint64_t mw_utf8_validate_with_errors_avx512(const uint8_t *ptr_src, size_t len_src);
extern uint64_t mw_utf8_validate_avx2(const uint8_t *ptr_src, size_t len_src);
extern uint64_t mw_utf8_validate_with_errors_avx2(const uint8_t *ptr_src, size_t len_src);
extern uint64_t mw_utf8_validate_scalar(const uint8_t *ptr_src, size_t len_src);
extern uint64_t mw_utf8_validate_with_errors_scalar(const uint8_t *ptr_src, size_t len_src);
#elif defined(__aarch64__) || defined(_M_ARM64)
extern uint64_t mw_utf8_validate_arm64(const uint8_t *ptr_src, size_t len_src);
extern uint64_t mw_utf8_validate_with_errors_arm64(const uint8_t *ptr_src, size_t len_src);
extern uint64_t mw_utf8_validate_neon(const uint8_t *ptr_src, size_t len_src, uint8_t *ptr_scratch, size_t len_scratch);
extern uint64_t mw_utf8_validate_with_errors_neon(const uint8_t *ptr_src, size_t len_src, uint8_t *ptr_scratch, size_t len_scratch);
#endif

#undef MW_ABI_ASSERT
#ifdef __cplusplus
}
#endif
