/* Mallow standard library: pkg/search multi-tier zero-SIGILL CPU + NVIDIA PTX GPU C11 header. */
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
    MW_SEARCH_TIER_SCALAR = 0,
    MW_SEARCH_TIER_BASE   = 1,
    MW_SEARCH_TIER_AVX2   = 2,
    MW_SEARCH_TIER_AVX512 = 3,
    MW_SEARCH_TIER_ARM64  = 4,
    MW_SEARCH_TIER_GPU    = 5,
};

/* --- Tier Introspection --- */
extern uint32_t mw_search_hw_cpu_tier(void);
extern uint32_t mw_search_cpu_tier(void);
extern uint32_t mw_search_active_tier(void);
extern int mw_search_gpu_available(void);
extern const char *mw_search_gpu_device_name(void);
extern const char *mw_search_tier_name(uint32_t tier);

/* --- Auto-Dispatched Entrypoints (GPU when len >= threshold & available, else best CPU tier) --- */
extern uint64_t mw_memchr_u8(const uint8_t *ptr_hay, size_t len_hay, uint8_t needle);
extern uint64_t mw_count_byte_u8(const uint8_t *ptr_hay, size_t len_hay, uint8_t needle);
extern uint64_t mw_find_literal_u8(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
extern uint64_t mw_count_matching_lines_u8(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);

/* --- CPU-Only Dispatched Entrypoints (best CPU SIMD tier; never touches GPU/dlopen) --- */
extern uint64_t mw_memchr_u8_cpu(const uint8_t *ptr_hay, size_t len_hay, uint8_t needle);
extern uint64_t mw_count_byte_u8_cpu(const uint8_t *ptr_hay, size_t len_hay, uint8_t needle);
extern uint64_t mw_find_literal_u8_cpu(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
extern uint64_t mw_count_matching_lines_u8_cpu(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);

/* --- GPU-Preferred Entrypoints (CPU if there is no GPU or the haystack is not 16-byte aligned) --- */
extern uint64_t mw_memchr_u8_gpu(const uint8_t *ptr_hay, size_t len_hay, uint8_t needle);
extern uint64_t mw_count_byte_u8_gpu(const uint8_t *ptr_hay, size_t len_hay, uint8_t needle);
extern uint64_t mw_find_literal_u8_gpu(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
extern uint64_t mw_count_matching_lines_u8_gpu(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);

/* --- Explicit Safe CPU Tier Entrypoints (clamped to hardware CPUID; never SIGILLs) --- */
extern uint64_t mw_memchr_u8_tier(const uint8_t *ptr_hay, size_t len_hay, uint8_t needle, uint32_t max_tier);
extern uint64_t mw_count_byte_u8_tier(const uint8_t *ptr_hay, size_t len_hay, uint8_t needle, uint32_t max_tier);
extern uint64_t mw_find_literal_u8_tier(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle, uint32_t max_tier);
extern uint64_t mw_count_matching_lines_u8_tier(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle, uint32_t max_tier);

/* --- Resident-VRAM Multi-Query GPU Handle (zero H2D copy across repeated queries) --- */
typedef struct mw_gpu_haystack mw_gpu_haystack_t;
extern mw_gpu_haystack_t *mw_gpu_haystack_create(const uint8_t *ptr_hay, size_t len_hay);
extern void mw_gpu_haystack_destroy(mw_gpu_haystack_t *h);
extern uint64_t mw_gpu_haystack_count_byte(mw_gpu_haystack_t *h, uint8_t needle);
extern uint64_t mw_gpu_haystack_memchr(mw_gpu_haystack_t *h, uint8_t needle);
extern uint64_t mw_gpu_haystack_find_literal(mw_gpu_haystack_t *h, const uint8_t *ptr_needle, size_t len_needle);
extern uint64_t mw_gpu_haystack_count_matching_lines(mw_gpu_haystack_t *h, const uint8_t *ptr_needle, size_t len_needle);
extern uint64_t mw_gpu_haystack_open(const uint8_t *ptr_hay, size_t len_hay);
extern void mw_gpu_haystack_close(uint64_t handle);
extern uint64_t mw_gpu_haystack_count_byte_h(uint64_t handle, uint8_t needle);
extern uint64_t mw_gpu_haystack_memchr_h(uint64_t handle, uint8_t needle);
extern uint64_t mw_gpu_haystack_find_h(uint64_t handle, const uint8_t *ptr_needle, size_t len_needle);
extern uint64_t mw_gpu_haystack_count_lines_h(uint64_t handle, const uint8_t *ptr_needle, size_t len_needle);

/* --- GPU runners registered with the generated dispatcher. False means nothing was written. --- */
extern bool mw_gpu_try_count_byte(const uint8_t *hay, size_t hay_len, uint8_t needle, uint64_t *out);
extern bool mw_gpu_try_memchr(const uint8_t *hay, size_t hay_len, uint8_t needle, uint64_t *out);
extern bool mw_gpu_try_find_literal(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen, uint64_t *out);
extern bool mw_gpu_try_count_matching_lines(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen, uint64_t *out);

/* --- Direct Lean-verified tier kernels --- */
#if defined(__x86_64__) || defined(_M_X64)
extern uint64_t mw_memchr_u8_avx512(const uint8_t *ptr_hay, size_t len_hay, uint8_t needle);
extern uint64_t mw_count_byte_u8_avx512(const uint8_t *ptr_hay, size_t len_hay, uint8_t needle);
extern uint64_t mw_find_literal_u8_avx512(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
extern uint64_t mw_count_matching_lines_u8_avx512(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);

extern uint64_t mw_memchr_u8_avx2(const uint8_t *ptr_hay, size_t len_hay, uint8_t needle);
extern uint64_t mw_count_byte_u8_avx2(const uint8_t *ptr_hay, size_t len_hay, uint8_t needle);
extern uint64_t mw_find_literal_u8_avx2(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
extern uint64_t mw_count_matching_lines_u8_avx2(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);

extern uint64_t mw_memchr_u8_base(const uint8_t *ptr_hay, size_t len_hay, uint8_t needle);
extern uint64_t mw_count_byte_u8_base(const uint8_t *ptr_hay, size_t len_hay, uint8_t needle);
extern uint64_t mw_find_literal_u8_base(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
extern uint64_t mw_count_matching_lines_u8_base(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
#elif defined(__aarch64__) || defined(_M_ARM64)
extern uint64_t mw_memchr_u8_arm64(const uint8_t *ptr_hay, size_t len_hay, uint8_t needle);
extern uint64_t mw_count_byte_u8_arm64(const uint8_t *ptr_hay, size_t len_hay, uint8_t needle);
extern uint64_t mw_find_literal_u8_arm64(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
extern uint64_t mw_count_matching_lines_u8_arm64(const uint8_t *ptr_hay, size_t len_hay, const uint8_t *ptr_needle, size_t len_needle);
#endif

static inline uint64_t mw_mw_memchr_u8(mw_slice_u8_t hay, uint8_t needle) {
    return mw_memchr_u8(hay.ptr, hay.len, needle);
}
static inline uint64_t mw_mw_count_byte_u8(mw_slice_u8_t hay, uint8_t needle) {
    return mw_count_byte_u8(hay.ptr, hay.len, needle);
}
static inline uint64_t mw_mw_find_literal_u8(mw_slice_u8_t hay, mw_slice_u8_t needle) {
    return mw_find_literal_u8(hay.ptr, hay.len, needle.ptr, needle.len);
}
static inline uint64_t mw_mw_count_matching_lines_u8(mw_slice_u8_t hay, mw_slice_u8_t needle) {
    return mw_count_matching_lines_u8(hay.ptr, hay.len, needle.ptr, needle.len);
}

#undef MW_ABI_ASSERT
#ifdef __cplusplus
}
#endif
