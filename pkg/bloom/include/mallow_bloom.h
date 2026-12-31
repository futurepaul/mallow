/* Mallow standard library: pkg/bloom multi-tier zero-SIGILL C11 header. */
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
    MW_BLOOM_TIER_SCALAR = 0,
    MW_BLOOM_TIER_BASE   = 1,
    MW_BLOOM_TIER_AVX2   = 2,
    MW_BLOOM_TIER_AVX512 = 3,
};

/* Dispatched entrypoints (CPUID + XGETBV(0) checked; never SIGILLs). */
extern void mw_bloom_psf_h_b8_row_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                      uint64_t px_lo, uint64_t px_hi);
extern void mw_bloom_psf_v_b8_row_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                      uint64_t row_floats, uint64_t y);
extern void mw_bloom_psf_reduce_v_b9_row_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                             uint64_t row_floats, uint64_t y_out);
extern void mw_bloom_blend_lerp_rgba_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                         float k_rgb, float k_a);
extern void mw_bloom_expand_tap13_row_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                          uint64_t row_floats, uint64_t y_out, float k_rgb, float k_a);

/* Checked per-tier entrypoints (clamped safely to hardware CPUID; never SIGILLs). */
extern void mw_bloom_psf_h_b8_row_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                           uint64_t px_lo, uint64_t px_hi, uint32_t max_tier);
extern void mw_bloom_psf_v_b8_row_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                           uint64_t row_floats, uint64_t y, uint32_t max_tier);
extern void mw_bloom_psf_reduce_v_b9_row_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                                  uint64_t row_floats, uint64_t y_out, uint32_t max_tier);
extern void mw_bloom_blend_lerp_rgba_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                              float k_rgb, float k_a, uint32_t max_tier);
extern void mw_bloom_expand_tap13_row_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                               uint64_t row_floats, uint64_t y_out, float k_rgb, float k_a,
                                               uint32_t max_tier);

/* Tier introspection. */
extern uint32_t mw_bloom_active_tier(void);
extern uint32_t mw_bloom_hw_tier(void);
extern const char *mw_bloom_tier_name(uint32_t tier);

/* Lean-4 PTX-certified NVIDIA GPU tier (lazy dlopen("libcuda.so.1"), returns 0 if unavailable / MALLOW_GPU=0). */
extern int mw_bloom_gpu_available(void);
extern const char *mw_bloom_gpu_device_name(void);
extern int mw_bloom_psf_b8_rgba_f32_gpu(float *dst, const float *src, uint32_t width, uint32_t height);
extern int mw_bloom_psf_reduce_v_b9_rgba_f32_gpu(float *dst, const float *src,
                                                 uint32_t width, uint32_t src_h, uint32_t dst_h);
extern int mw_bloom_blend_lerp_rgba_f32_gpu(float *dst, const float *src, uint32_t num_px, float k_rgb, float k_a);
extern int mw_bloom_expand_tap13_rgba_f32_gpu(float *dst, const float *src,
                                              uint32_t src_w, uint32_t src_h, float k_rgb, float k_a);

/*
 * GPU at any size if there is one, else the best CPU tier. Also the CPU when a buffer that
 * the GPU kernel reads 16 bytes at a time is not 16-byte aligned (see bloom_pack.h).
 */
extern void mw_bloom_blend_lerp_rgba_f32_auto(float *dst, size_t dst_len, const float *src, size_t src_len,
                                              float k_rgb, float k_a);

/* Length-checked forms of the GPU entry points above, for slices. Return 0 without touching the output
 * if a slice is too short. */
extern int mw_bloom_psf_b8_rgba_f32_gpu_checked(float *dst, size_t dst_len, const float *src, size_t src_len,
                                                uint32_t width, uint32_t height);

/* Direct Lean-verified tier kernels (call only after checking CPUID/arch). */
#if defined(__x86_64__) || defined(_M_X64)
extern void mw_bloom_psf_h_b8_row_f32_avx512(float *dst, size_t dst_len, const float *src, size_t src_len,
                                             uint64_t px_lo, uint64_t px_hi);
extern void mw_bloom_psf_v_b8_row_f32_avx512(float *dst, size_t dst_len, const float *src, size_t src_len,
                                             uint64_t row_floats, uint64_t y);
extern void mw_bloom_psf_reduce_v_b9_row_f32_avx512(float *dst, size_t dst_len, const float *src, size_t src_len,
                                                    uint64_t row_floats, uint64_t y_out);
extern void mw_bloom_blend_lerp_rgba_f32_avx512(float *dst, size_t dst_len, const float *src, size_t src_len,
                                                float k_rgb, float k_a);
extern void mw_bloom_expand_tap13_row_f32_avx512(float *dst, size_t dst_len, const float *src, size_t src_len,
                                                 uint64_t row_floats, uint64_t y_out, float k_rgb, float k_a);

extern void mw_bloom_psf_h_b8_row_f32_avx2(float *dst, size_t dst_len, const float *src, size_t src_len,
                                           uint64_t px_lo, uint64_t px_hi);
extern void mw_bloom_psf_v_b8_row_f32_avx2(float *dst, size_t dst_len, const float *src, size_t src_len,
                                           uint64_t row_floats, uint64_t y);
extern void mw_bloom_psf_reduce_v_b9_row_f32_avx2(float *dst, size_t dst_len, const float *src, size_t src_len,
                                                  uint64_t row_floats, uint64_t y_out);
extern void mw_bloom_blend_lerp_rgba_f32_avx2(float *dst, size_t dst_len, const float *src, size_t src_len,
                                              float k_rgb, float k_a);
extern void mw_bloom_expand_tap13_row_f32_avx2(float *dst, size_t dst_len, const float *src, size_t src_len,
                                               uint64_t row_floats, uint64_t y_out, float k_rgb, float k_a);

extern void mw_bloom_psf_h_b8_row_f32_base(float *dst, size_t dst_len, const float *src, size_t src_len,
                                           uint64_t px_lo, uint64_t px_hi);
extern void mw_bloom_psf_v_b8_row_f32_base(float *dst, size_t dst_len, const float *src, size_t src_len,
                                           uint64_t row_floats, uint64_t y);
extern void mw_bloom_psf_reduce_v_b9_row_f32_base(float *dst, size_t dst_len, const float *src, size_t src_len,
                                                  uint64_t row_floats, uint64_t y_out);
extern void mw_bloom_blend_lerp_rgba_f32_base(float *dst, size_t dst_len, const float *src, size_t src_len,
                                              float k_rgb, float k_a);
extern void mw_bloom_expand_tap13_row_f32_base(float *dst, size_t dst_len, const float *src, size_t src_len,
                                               uint64_t row_floats, uint64_t y_out, float k_rgb, float k_a);
#endif

#undef MW_ABI_ASSERT
#ifdef __cplusplus
}
#endif
