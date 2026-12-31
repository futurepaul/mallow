/* Mallow standard library: pkg/audio multi-tier zero-SIGILL C11 header. */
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
    MW_AUDIO_TIER_SCALAR = 0,
    MW_AUDIO_TIER_BASE   = 1,
    MW_AUDIO_TIER_AVX2   = 2,
    MW_AUDIO_TIER_AVX512 = 3,
};

/* Dispatched entrypoints (CPUID + XGETBV(0) checked; never SIGILLs). */
extern void mw_audio_mix_scaled_f32(float *dst, size_t dst_len, const float *src, size_t src_len, float gain);
extern void mw_audio_mix_ducked_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                    const float *env, size_t env_len, float gain);
extern void mw_audio_clip_f32(float *dst, size_t dst_len, const float *src, size_t src_len, float lo, float hi);
extern float mw_audio_rms_sum_sq_f32(const float *src, size_t src_len);
extern void mw_audio_fir_convolve_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                      const float *ir, size_t ir_len);

/* Checked per-tier entrypoints (clamped safely to hardware CPUID; never SIGILLs). */
extern void mw_audio_mix_scaled_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                         float gain, uint32_t max_tier);
extern void mw_audio_mix_ducked_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                         const float *env, size_t env_len, float gain, uint32_t max_tier);
extern void mw_audio_clip_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                   float lo, float hi, uint32_t max_tier);
extern float mw_audio_rms_sum_sq_f32_tier(const float *src, size_t src_len, uint32_t max_tier);
extern void mw_audio_fir_convolve_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                           const float *ir, size_t ir_len, uint32_t max_tier);

/* Tier introspection. */
extern uint32_t mw_audio_active_tier(void);
extern uint32_t mw_audio_hw_tier(void);
extern const char *mw_audio_tier_name(uint32_t tier);

/* Lean-4 PTX-certified NVIDIA GPU tier (lazy dlopen("libcuda.so.1"), returns 0 if unavailable / MALLOW_GPU=0). */
extern int mw_audio_gpu_available(void);
extern const char *mw_audio_gpu_device_name(void);
extern int mw_audio_mix_scaled_f32_gpu(float *dst, const float *src, uint32_t n, float gain);
extern int mw_audio_mix_ducked_f32_gpu(float *dst, const float *src, const float *env, uint32_t n, float gain);
extern int mw_audio_clip_f32_gpu(float *dst, const float *src, uint32_t n, float lo, float hi);
extern int mw_audio_rms_sum_sq_f32_gpu(const float *src, uint32_t n, float *out_sum_sq);
extern int mw_audio_fir_convolve_f32_gpu(float *dst, const float *src, uint32_t src_n,
                                         const float *ir, uint32_t ir_n, uint32_t dst_n);

/*
 * GPU at any size if there is one, else the best CPU tier. Also the CPU when a buffer that
 * the GPU kernel reads 16 bytes at a time is not 16-byte aligned (see audio_pack.h).
 */
extern void mw_audio_mix_scaled_f32_auto(float *dst, size_t dst_len, const float *src, size_t src_len, float gain);
extern void mw_audio_mix_ducked_f32_auto(float *dst, size_t dst_len, const float *src, size_t src_len,
                                         const float *env, size_t env_len, float gain);
extern void mw_audio_clip_f32_auto(float *dst, size_t dst_len, const float *src, size_t src_len, float lo,
                                   float hi);
extern float mw_audio_rms_sum_sq_f32_auto(const float *src, size_t src_len);
extern void mw_audio_fir_convolve_f32_auto(float *dst, size_t dst_len, const float *src, size_t src_len,
                                           const float *ir, size_t ir_len);

/* Direct Lean-verified tier kernels (call only after checking CPUID/arch). */
#if defined(__x86_64__) || defined(_M_X64)
extern void mw_audio_mix_scaled_f32_avx512(float *dst, size_t dst_len, const float *src, size_t src_len, float gain);
extern void mw_audio_mix_ducked_f32_avx512(float *dst, size_t dst_len, const float *src, size_t src_len,
                                           const float *env, size_t env_len, float gain);
extern void mw_audio_clip_f32_avx512(float *dst, size_t dst_len, const float *src, size_t src_len, float lo, float hi);
extern float mw_audio_rms_sum_sq_f32_avx512(const float *src, size_t src_len);
extern void mw_audio_fir_convolve_f32_avx512(float *dst, size_t dst_len, const float *src, size_t src_len,
                                             const float *ir, size_t ir_len);

extern void mw_audio_mix_scaled_f32_avx2(float *dst, size_t dst_len, const float *src, size_t src_len, float gain);
extern void mw_audio_mix_ducked_f32_avx2(float *dst, size_t dst_len, const float *src, size_t src_len,
                                         const float *env, size_t env_len, float gain);
extern void mw_audio_clip_f32_avx2(float *dst, size_t dst_len, const float *src, size_t src_len, float lo, float hi);
extern float mw_audio_rms_sum_sq_f32_avx2(const float *src, size_t src_len);
extern void mw_audio_fir_convolve_f32_avx2(float *dst, size_t dst_len, const float *src, size_t src_len,
                                           const float *ir, size_t ir_len);

extern void mw_audio_mix_scaled_f32_base(float *dst, size_t dst_len, const float *src, size_t src_len, float gain);
extern void mw_audio_mix_ducked_f32_base(float *dst, size_t dst_len, const float *src, size_t src_len,
                                         const float *env, size_t env_len, float gain);
extern void mw_audio_clip_f32_base(float *dst, size_t dst_len, const float *src, size_t src_len, float lo, float hi);
extern float mw_audio_rms_sum_sq_f32_base(const float *src, size_t src_len);
extern void mw_audio_fir_convolve_f32_base(float *dst, size_t dst_len, const float *src, size_t src_len,
                                           const float *ir, size_t ir_len);
#endif

#undef MW_ABI_ASSERT
#ifdef __cplusplus
}
#endif
