/* Generated Mallow C11 dispatch API. */
#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#define MW_ABI_ASSERT static_assert
#define MW_ABI_ALIGNOF alignof
#else
#define MW_ABI_ASSERT _Static_assert
#define MW_ABI_ALIGNOF _Alignof
#endif
#ifndef MW_DISPATCH_TIER_DEFINED
#define MW_DISPATCH_TIER_DEFINED
typedef enum {
    MW_TIER_NONE, MW_TIER_GPU, MW_TIER_AVX512, MW_TIER_AVX2,
    MW_TIER_BASE, MW_TIER_NEON, MW_TIER_WASM32, MW_TIER_SCALAR
} mw_dispatch_tier;
#endif
#ifndef MW_DEFINED_slice_u8
#define MW_DEFINED_slice_u8
typedef struct { const uint8_t *ptr; size_t len; } mw_slice_u8_t;
typedef struct { uint8_t *ptr; size_t len; } mw_mut_slice_u8_t;
#endif
#ifndef MW_DEFINED_slice_i8
#define MW_DEFINED_slice_i8
typedef struct { const int8_t *ptr; size_t len; } mw_slice_i8_t;
typedef struct { int8_t *ptr; size_t len; } mw_mut_slice_i8_t;
#endif
#ifndef MW_DEFINED_slice_u16
#define MW_DEFINED_slice_u16
typedef struct { const uint16_t *ptr; size_t len; } mw_slice_u16_t;
typedef struct { uint16_t *ptr; size_t len; } mw_mut_slice_u16_t;
#endif
#ifndef MW_DEFINED_slice_i16
#define MW_DEFINED_slice_i16
typedef struct { const int16_t *ptr; size_t len; } mw_slice_i16_t;
typedef struct { int16_t *ptr; size_t len; } mw_mut_slice_i16_t;
#endif
#ifndef MW_DEFINED_slice_u32
#define MW_DEFINED_slice_u32
typedef struct { const uint32_t *ptr; size_t len; } mw_slice_u32_t;
typedef struct { uint32_t *ptr; size_t len; } mw_mut_slice_u32_t;
#endif
#ifndef MW_DEFINED_slice_i32
#define MW_DEFINED_slice_i32
typedef struct { const int32_t *ptr; size_t len; } mw_slice_i32_t;
typedef struct { int32_t *ptr; size_t len; } mw_mut_slice_i32_t;
#endif
#ifndef MW_DEFINED_slice_u64
#define MW_DEFINED_slice_u64
typedef struct { const uint64_t *ptr; size_t len; } mw_slice_u64_t;
typedef struct { uint64_t *ptr; size_t len; } mw_mut_slice_u64_t;
#endif
#ifndef MW_DEFINED_slice_i64
#define MW_DEFINED_slice_i64
typedef struct { const int64_t *ptr; size_t len; } mw_slice_i64_t;
typedef struct { int64_t *ptr; size_t len; } mw_mut_slice_i64_t;
#endif
#ifndef MW_DEFINED_slice_f32
#define MW_DEFINED_slice_f32
typedef struct { const float *ptr; size_t len; } mw_slice_f32_t;
typedef struct { float *ptr; size_t len; } mw_mut_slice_f32_t;
#endif
#ifndef MW_DEFINED_slice_f64
#define MW_DEFINED_slice_f64
typedef struct { const double *ptr; size_t len; } mw_slice_f64_t;
typedef struct { double *ptr; size_t len; } mw_mut_slice_f64_t;
#endif
#ifndef MW_DEFINED_slice_bool
#define MW_DEFINED_slice_bool
typedef struct { const bool *ptr; size_t len; } mw_slice_bool_t;
typedef struct { bool *ptr; size_t len; } mw_mut_slice_bool_t;
#endif

/* Last completed call on this thread, initially MW_TIER_NONE. */
mw_dispatch_tier mw_audio_pack_active_tier(void);
const char *mw_audio_pack_tier_name(void);
/* Tier named by MALLOW_CPU_TIER=avx512|avx2|base|scalar, else MW_TIER_NONE. Read once. */
mw_dispatch_tier mw_audio_pack_tier_cap(void);
#ifndef mw_dispatch_active_tier
#define mw_dispatch_active_tier mw_audio_pack_active_tier
#define mw_dispatch_tier_name mw_audio_pack_tier_name
#endif

#define MW_ABI_audio_pack_clip_f32 UINT64_C(0x65ff743bccc5942a)
void mw_audio_pack_auto_clip_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_lo, float arg_hi);
void mw_audio_pack_cpu_clip_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_lo, float arg_hi);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_audio_pack_select_clip_f32(mw_dispatch_tier best);
void mw_audio_pack_capped_clip_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_lo, float arg_hi, mw_dispatch_tier best);
/* mw_gpu_audio_clip_f32: return false without modifying inputs/outputs to retry on CPU. */
typedef bool (*mw_audio_pack_gpu_clip_f32_fn)(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_lo, float arg_hi);
void mw_audio_pack_gpu_clip_f32_register(mw_audio_pack_gpu_clip_f32_fn runner);

#define MW_ABI_audio_pack_fir_convolve_f32 UINT64_C(0x0eff0fc803728cf7)
void mw_audio_pack_auto_fir_convolve_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_ir, size_t len_ir);
void mw_audio_pack_cpu_fir_convolve_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_ir, size_t len_ir);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_audio_pack_select_fir_convolve_f32(mw_dispatch_tier best);
void mw_audio_pack_capped_fir_convolve_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_ir, size_t len_ir, mw_dispatch_tier best);
/* mw_gpu_audio_fir_convolve_f32: return false without modifying inputs/outputs to retry on CPU. */
typedef bool (*mw_audio_pack_gpu_fir_convolve_f32_fn)(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_ir, size_t len_ir);
void mw_audio_pack_gpu_fir_convolve_f32_register(mw_audio_pack_gpu_fir_convolve_f32_fn runner);

#define MW_ABI_audio_pack_mix_ducked_f32 UINT64_C(0xd1cfac6fbba46a10)
void mw_audio_pack_auto_mix_ducked_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_env, size_t len_env, float arg_gain);
void mw_audio_pack_cpu_mix_ducked_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_env, size_t len_env, float arg_gain);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_audio_pack_select_mix_ducked_f32(mw_dispatch_tier best);
void mw_audio_pack_capped_mix_ducked_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_env, size_t len_env, float arg_gain, mw_dispatch_tier best);
/* mw_gpu_audio_mix_ducked_f32: return false without modifying inputs/outputs to retry on CPU. */
/* requires_align16: only called when ptr_dst is 16-byte aligned. */
/* requires_align16: only called when ptr_src is 16-byte aligned. */
/* requires_align16: only called when ptr_env is 16-byte aligned. */
typedef bool (*mw_audio_pack_gpu_mix_ducked_f32_fn)(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_env, size_t len_env, float arg_gain);
void mw_audio_pack_gpu_mix_ducked_f32_register(mw_audio_pack_gpu_mix_ducked_f32_fn runner);

#define MW_ABI_audio_pack_mix_scaled_f32 UINT64_C(0x044802a3843c466d)
void mw_audio_pack_auto_mix_scaled_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_gain);
void mw_audio_pack_cpu_mix_scaled_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_gain);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_audio_pack_select_mix_scaled_f32(mw_dispatch_tier best);
void mw_audio_pack_capped_mix_scaled_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_gain, mw_dispatch_tier best);
/* mw_gpu_audio_mix_scaled_f32: return false without modifying inputs/outputs to retry on CPU. */
/* requires_align16: only called when ptr_dst is 16-byte aligned. */
/* requires_align16: only called when ptr_src is 16-byte aligned. */
typedef bool (*mw_audio_pack_gpu_mix_scaled_f32_fn)(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_gain);
void mw_audio_pack_gpu_mix_scaled_f32_register(mw_audio_pack_gpu_mix_scaled_f32_fn runner);

#define MW_ABI_audio_pack_rms_sum_sq_f32 UINT64_C(0xb2538672d3ebc663)
float mw_audio_pack_auto_rms_sum_sq_f32(const float *ptr_src, size_t len_src);
float mw_audio_pack_cpu_rms_sum_sq_f32(const float *ptr_src, size_t len_src);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_audio_pack_select_rms_sum_sq_f32(mw_dispatch_tier best);
float mw_audio_pack_capped_rms_sum_sq_f32(const float *ptr_src, size_t len_src, mw_dispatch_tier best);
/* mw_gpu_audio_rms_sum_sq_f32: return false without modifying inputs/outputs to retry on CPU. */
/* requires_align16: only called when ptr_src is 16-byte aligned. */
typedef bool (*mw_audio_pack_gpu_rms_sum_sq_f32_fn)(const float *ptr_src, size_t len_src, float *result);
void mw_audio_pack_gpu_rms_sum_sq_f32_register(mw_audio_pack_gpu_rms_sum_sq_f32_fn runner);
#undef MW_ABI_ASSERT
#undef MW_ABI_ALIGNOF
#ifdef __cplusplus
}
#endif
