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
mw_dispatch_tier mw_blur_pack_active_tier(void);
const char *mw_blur_pack_tier_name(void);
/* Tier named by MALLOW_CPU_TIER=avx512|avx2|base|scalar, else MW_TIER_NONE. Read once. */
mw_dispatch_tier mw_blur_pack_tier_cap(void);
#ifndef mw_dispatch_active_tier
#define mw_dispatch_active_tier mw_blur_pack_active_tier
#define mw_dispatch_tier_name mw_blur_pack_tier_name
#endif

#define MW_ABI_blur_pack_h_mid_rgba_f32 UINT64_C(0xe90a7bd3b231f066)
void mw_blur_pack_auto_h_mid_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius);
void mw_blur_pack_cpu_h_mid_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_blur_pack_select_h_mid_rgba_f32(mw_dispatch_tier best);
void mw_blur_pack_capped_h_mid_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius, mw_dispatch_tier best);

#define MW_ABI_blur_pack_h_mid_rgba_f32_fma UINT64_C(0x2d2a42eb61337862)
void mw_blur_pack_auto_h_mid_rgba_f32_fma(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius);
void mw_blur_pack_cpu_h_mid_rgba_f32_fma(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_blur_pack_select_h_mid_rgba_f32_fma(mw_dispatch_tier best);
void mw_blur_pack_capped_h_mid_rgba_f32_fma(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_mid_lo, uint64_t arg_mid_hi, uint64_t arg_radius, mw_dispatch_tier best);

#define MW_ABI_blur_pack_v_mid_rgba_f32 UINT64_C(0xf86e808ab79ca483)
void mw_blur_pack_auto_v_mid_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius);
void mw_blur_pack_cpu_v_mid_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_blur_pack_select_v_mid_rgba_f32(mw_dispatch_tier best);
void mw_blur_pack_capped_v_mid_rgba_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius, mw_dispatch_tier best);

#define MW_ABI_blur_pack_v_mid_rgba_f32_fma UINT64_C(0xa63b5947ac5b6e48)
void mw_blur_pack_auto_v_mid_rgba_f32_fma(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius);
void mw_blur_pack_cpu_v_mid_rgba_f32_fma(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_blur_pack_select_v_mid_rgba_f32_fma(mw_dispatch_tier best);
void mw_blur_pack_capped_v_mid_rgba_f32_fma(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_weights, size_t len_weights, uint64_t arg_row_floats, uint64_t arg_y, uint64_t arg_x_lo, uint64_t arg_x_hi, uint64_t arg_radius, mw_dispatch_tier best);
#undef MW_ABI_ASSERT
#undef MW_ABI_ALIGNOF
#ifdef __cplusplus
}
#endif
