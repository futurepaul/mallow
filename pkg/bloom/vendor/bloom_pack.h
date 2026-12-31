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
mw_dispatch_tier mw_bloom_pack_active_tier(void);
const char *mw_bloom_pack_tier_name(void);
/* Tier named by MALLOW_CPU_TIER=avx512|avx2|base|scalar, else MW_TIER_NONE. Read once. */
mw_dispatch_tier mw_bloom_pack_tier_cap(void);
#ifndef mw_dispatch_active_tier
#define mw_dispatch_active_tier mw_bloom_pack_active_tier
#define mw_dispatch_tier_name mw_bloom_pack_tier_name
#endif

#define MW_ABI_bloom_pack_blend_lerp_rgba_f32 UINT64_C(0xc08b50a7d5949fc4)
void mw_bloom_pack_auto_blend_lerp_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_k_rgb, float arg_k_a);
void mw_bloom_pack_cpu_blend_lerp_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_k_rgb, float arg_k_a);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_bloom_pack_select_blend_lerp_rgba_f32(mw_dispatch_tier best);
void mw_bloom_pack_capped_blend_lerp_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_k_rgb, float arg_k_a, mw_dispatch_tier best);
/* mw_gpu_bloom_blend_lerp_rgba_f32: return false without modifying inputs/outputs to retry on CPU. */
/* requires_align16: only called when ptr_dst is 16-byte aligned. */
/* requires_align16: only called when ptr_src is 16-byte aligned. */
typedef bool (*mw_bloom_pack_gpu_blend_lerp_rgba_f32_fn)(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, float arg_k_rgb, float arg_k_a);
void mw_bloom_pack_gpu_blend_lerp_rgba_f32_register(mw_bloom_pack_gpu_blend_lerp_rgba_f32_fn runner);

#define MW_ABI_bloom_pack_expand_tap13_row_f32 UINT64_C(0xc7211d0a664cc70d)
void mw_bloom_pack_auto_expand_tap13_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out, float arg_k_rgb, float arg_k_a);
void mw_bloom_pack_cpu_expand_tap13_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out, float arg_k_rgb, float arg_k_a);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_bloom_pack_select_expand_tap13_row_f32(mw_dispatch_tier best);
void mw_bloom_pack_capped_expand_tap13_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out, float arg_k_rgb, float arg_k_a, mw_dispatch_tier best);

#define MW_ABI_bloom_pack_psf_h_b8_row_f32 UINT64_C(0x4c4bdce094c911b6)
void mw_bloom_pack_auto_psf_h_b8_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_px_lo, uint64_t arg_px_hi);
void mw_bloom_pack_cpu_psf_h_b8_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_px_lo, uint64_t arg_px_hi);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_bloom_pack_select_psf_h_b8_row_f32(mw_dispatch_tier best);
void mw_bloom_pack_capped_psf_h_b8_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_px_lo, uint64_t arg_px_hi, mw_dispatch_tier best);

#define MW_ABI_bloom_pack_psf_reduce_v_b9_row_f32 UINT64_C(0x2a952bc5ad268e93)
void mw_bloom_pack_auto_psf_reduce_v_b9_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out);
void mw_bloom_pack_cpu_psf_reduce_v_b9_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_bloom_pack_select_psf_reduce_v_b9_row_f32(mw_dispatch_tier best);
void mw_bloom_pack_capped_psf_reduce_v_b9_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y_out, mw_dispatch_tier best);

#define MW_ABI_bloom_pack_psf_v_b8_row_f32 UINT64_C(0xba52a3407bdee746)
void mw_bloom_pack_auto_psf_v_b8_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y);
void mw_bloom_pack_cpu_psf_v_b8_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_bloom_pack_select_psf_v_b8_row_f32(mw_dispatch_tier best);
void mw_bloom_pack_capped_psf_v_b8_row_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, uint64_t arg_row_floats, uint64_t arg_y, mw_dispatch_tier best);
#undef MW_ABI_ASSERT
#undef MW_ABI_ALIGNOF
#ifdef __cplusplus
}
#endif
