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
mw_dispatch_tier mw_cinema_pack_active_tier(void);
const char *mw_cinema_pack_tier_name(void);
/* Tier named by MALLOW_CPU_TIER=avx512|avx2|base|scalar, else MW_TIER_NONE. Read once. */
mw_dispatch_tier mw_cinema_pack_tier_cap(void);
#ifndef mw_dispatch_active_tier
#define mw_dispatch_active_tier mw_cinema_pack_active_tier
#define mw_dispatch_tier_name mw_cinema_pack_tier_name
#endif

#define MW_ABI_cinema_pack_encode_srgb_f32 UINT64_C(0x300f0e137c936c0c)
void mw_cinema_pack_auto_encode_srgb_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src);
void mw_cinema_pack_cpu_encode_srgb_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_cinema_pack_select_encode_srgb_f32(mw_dispatch_tier best);
void mw_cinema_pack_capped_encode_srgb_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, mw_dispatch_tier best);

#define MW_ABI_cinema_pack_grade_vig_srgb_f32 UINT64_C(0x2416ca4fd40da3d9)
void mw_cinema_pack_auto_grade_vig_srgb_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_glow, size_t len_glow, const float *ptr_gain, size_t len_gain);
void mw_cinema_pack_cpu_grade_vig_srgb_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_glow, size_t len_glow, const float *ptr_gain, size_t len_gain);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_cinema_pack_select_grade_vig_srgb_f32(mw_dispatch_tier best);
void mw_cinema_pack_capped_grade_vig_srgb_f32(float *ptr_dst, size_t len_dst, const float *ptr_src, size_t len_src, const float *ptr_glow, size_t len_glow, const float *ptr_gain, size_t len_gain, mw_dispatch_tier best);

#define MW_ABI_cinema_pack_grain_dither_row_f32 UINT64_C(0x20a4ceb395100581)
void mw_cinema_pack_auto_grain_dither_row_f32(float *ptr_dst_grain, size_t len_dst_grain, float *ptr_dst_dith, size_t len_dst_dith, uint32_t arg_hy_a0, uint32_t arg_hy_a1, uint32_t arg_hy_b0, uint32_t arg_hy_b1, uint32_t arg_hy_d0, uint32_t arg_hy_d1);
void mw_cinema_pack_cpu_grain_dither_row_f32(float *ptr_dst_grain, size_t len_dst_grain, float *ptr_dst_dith, size_t len_dst_dith, uint32_t arg_hy_a0, uint32_t arg_hy_a1, uint32_t arg_hy_b0, uint32_t arg_hy_b1, uint32_t arg_hy_d0, uint32_t arg_hy_d1);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_cinema_pack_select_grain_dither_row_f32(mw_dispatch_tier best);
void mw_cinema_pack_capped_grain_dither_row_f32(float *ptr_dst_grain, size_t len_dst_grain, float *ptr_dst_dith, size_t len_dst_dith, uint32_t arg_hy_a0, uint32_t arg_hy_a1, uint32_t arg_hy_b0, uint32_t arg_hy_b1, uint32_t arg_hy_d0, uint32_t arg_hy_d1, mw_dispatch_tier best);

#define MW_ABI_cinema_pack_load_bgra_srgb_f32 UINT64_C(0x4d0ec191dc460d2a)
void mw_cinema_pack_auto_load_bgra_srgb_f32(float *ptr_dst_rgba, size_t len_dst_rgba, const uint32_t *ptr_src_bgra, size_t len_src_bgra, const float *ptr_srgb_lut, size_t len_srgb_lut);
void mw_cinema_pack_cpu_load_bgra_srgb_f32(float *ptr_dst_rgba, size_t len_dst_rgba, const uint32_t *ptr_src_bgra, size_t len_src_bgra, const float *ptr_srgb_lut, size_t len_srgb_lut);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_cinema_pack_select_load_bgra_srgb_f32(mw_dispatch_tier best);
void mw_cinema_pack_capped_load_bgra_srgb_f32(float *ptr_dst_rgba, size_t len_dst_rgba, const uint32_t *ptr_src_bgra, size_t len_src_bgra, const float *ptr_srgb_lut, size_t len_srgb_lut, mw_dispatch_tier best);
#undef MW_ABI_ASSERT
#undef MW_ABI_ALIGNOF
#ifdef __cplusplus
}
#endif
