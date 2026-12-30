/* Mallow standard library: pkg/blur multi-tier zero-SIGILL C11 header. */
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

#ifndef MW_DEFINED_slice_f32
#define MW_DEFINED_slice_f32
typedef struct { const float *ptr; size_t len; } mw_slice_f32_t;
typedef struct { float *ptr; size_t len; } mw_mut_slice_f32_t;
#endif

enum {
    MW_BLUR_TIER_SCALAR = 0,
    MW_BLUR_TIER_BASE   = 1,
    MW_BLUR_TIER_AVX2   = 2,
    MW_BLUR_TIER_AVX512 = 3,
};

/* Dispatched entrypoints (CPUID + XGETBV(0) checked; never SIGILLs). */
extern void mw_blur_h_mid_rgba_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                   const float *weights, size_t weights_len,
                                   uint64_t mid_lo, uint64_t mid_hi, uint64_t radius);
extern void mw_blur_h_mid_rgba_f32_fma(float *dst, size_t dst_len, const float *src, size_t src_len,
                                       const float *weights, size_t weights_len,
                                       uint64_t mid_lo, uint64_t mid_hi, uint64_t radius);
extern void mw_blur_v_mid_rgba_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                   const float *weights, size_t weights_len,
                                   uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi, uint64_t radius);
extern void mw_blur_v_mid_rgba_f32_fma(float *dst, size_t dst_len, const float *src, size_t src_len,
                                       const float *weights, size_t weights_len,
                                       uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi, uint64_t radius);

/* Checked per-tier entrypoints (clamped safely to hardware CPUID; never SIGILLs). */
extern void mw_blur_h_mid_rgba_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                        const float *weights, size_t weights_len,
                                        uint64_t mid_lo, uint64_t mid_hi, uint64_t radius, uint32_t max_tier);
extern void mw_blur_h_mid_rgba_f32_fma_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                            const float *weights, size_t weights_len,
                                            uint64_t mid_lo, uint64_t mid_hi, uint64_t radius, uint32_t max_tier);
extern void mw_blur_v_mid_rgba_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                        const float *weights, size_t weights_len,
                                        uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi,
                                        uint64_t radius, uint32_t max_tier);
extern void mw_blur_v_mid_rgba_f32_fma_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                            const float *weights, size_t weights_len,
                                            uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi,
                                            uint64_t radius, uint32_t max_tier);

/* Tier introspection. */
extern uint32_t mw_blur_active_tier(void);
extern uint32_t mw_blur_hw_tier(void);
extern const char *mw_blur_tier_name(uint32_t tier);

/* Direct Lean-verified tier kernels (call only after checking CPUID/arch). */
#if defined(__x86_64__) || defined(_M_X64)
extern void mw_blur_h_mid_rgba_f32_avx512(float *dst, size_t dst_len, const float *src, size_t src_len,
                                          const float *weights, size_t weights_len,
                                          uint64_t mid_lo, uint64_t mid_hi, uint64_t radius);
extern void mw_blur_h_mid_rgba_f32_fma_avx512(float *dst, size_t dst_len, const float *src, size_t src_len,
                                              const float *weights, size_t weights_len,
                                              uint64_t mid_lo, uint64_t mid_hi, uint64_t radius);
extern void mw_blur_v_mid_rgba_f32_avx512(float *dst, size_t dst_len, const float *src, size_t src_len,
                                          const float *weights, size_t weights_len,
                                          uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi,
                                          uint64_t radius);
extern void mw_blur_v_mid_rgba_f32_fma_avx512(float *dst, size_t dst_len, const float *src, size_t src_len,
                                              const float *weights, size_t weights_len,
                                              uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi,
                                              uint64_t radius);

extern void mw_blur_h_mid_rgba_f32_avx2(float *dst, size_t dst_len, const float *src, size_t src_len,
                                        const float *weights, size_t weights_len,
                                        uint64_t mid_lo, uint64_t mid_hi, uint64_t radius);
extern void mw_blur_h_mid_rgba_f32_fma_avx2(float *dst, size_t dst_len, const float *src, size_t src_len,
                                            const float *weights, size_t weights_len,
                                            uint64_t mid_lo, uint64_t mid_hi, uint64_t radius);
extern void mw_blur_v_mid_rgba_f32_avx2(float *dst, size_t dst_len, const float *src, size_t src_len,
                                        const float *weights, size_t weights_len,
                                        uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi,
                                        uint64_t radius);
extern void mw_blur_v_mid_rgba_f32_fma_avx2(float *dst, size_t dst_len, const float *src, size_t src_len,
                                            const float *weights, size_t weights_len,
                                            uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi,
                                            uint64_t radius);

extern void mw_blur_h_mid_rgba_f32_base(float *dst, size_t dst_len, const float *src, size_t src_len,
                                        const float *weights, size_t weights_len,
                                        uint64_t mid_lo, uint64_t mid_hi, uint64_t radius);
extern void mw_blur_v_mid_rgba_f32_base(float *dst, size_t dst_len, const float *src, size_t src_len,
                                        const float *weights, size_t weights_len,
                                        uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi,
                                        uint64_t radius);
#endif

#undef MW_ABI_ASSERT
#ifdef __cplusplus
}
#endif
