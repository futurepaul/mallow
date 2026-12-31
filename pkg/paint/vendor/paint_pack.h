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
#ifndef MW_FWD_PaintCmd
#define MW_FWD_PaintCmd
typedef struct PaintCmd PaintCmd;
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
#ifndef MW_DEFINED_pool_PaintCmd
#define MW_DEFINED_pool_PaintCmd
typedef struct { const PaintCmd *ptr; size_t len; } mw_pool_PaintCmd_t;
typedef struct { PaintCmd *ptr; size_t len; } mw_mut_pool_PaintCmd_t;
#endif
#ifndef MW_DEFINED_slice_PaintCmd
#define MW_DEFINED_slice_PaintCmd
typedef struct { const PaintCmd *ptr; size_t len; } mw_slice_PaintCmd_t;
typedef struct { PaintCmd *ptr; size_t len; } mw_mut_slice_PaintCmd_t;
#endif

#ifndef MW_LAYOUT_PaintCmd_fd3b576896d58c93
#define MW_LAYOUT_PaintCmd_fd3b576896d58c93
struct __attribute__((aligned(16))) PaintCmd {
    uint32_t op;
    uint32_t width;
    uint32_t height;
    uint32_t clip_x0;
    uint32_t clip_y0;
    uint32_t clip_x1;
    uint32_t clip_y1;
    uint32_t x;
    uint32_t y;
    uint32_t w;
    uint32_t h;
    uint32_t color;
    uint32_t color2;
    uint32_t radius;
    uint32_t src_off;
    uint32_t src_pitch;
};
MW_ABI_ASSERT(sizeof(PaintCmd) == 64, "PaintCmd size");
MW_ABI_ASSERT(MW_ABI_ALIGNOF(PaintCmd) == 16, "PaintCmd alignment");
MW_ABI_ASSERT(offsetof(PaintCmd, op) == 0, "PaintCmd.op offset");
MW_ABI_ASSERT(sizeof(((PaintCmd *)0)->op) == 4, "PaintCmd.op size");
MW_ABI_ASSERT(offsetof(PaintCmd, width) == 4, "PaintCmd.width offset");
MW_ABI_ASSERT(sizeof(((PaintCmd *)0)->width) == 4, "PaintCmd.width size");
MW_ABI_ASSERT(offsetof(PaintCmd, height) == 8, "PaintCmd.height offset");
MW_ABI_ASSERT(sizeof(((PaintCmd *)0)->height) == 4, "PaintCmd.height size");
MW_ABI_ASSERT(offsetof(PaintCmd, clip_x0) == 12, "PaintCmd.clip_x0 offset");
MW_ABI_ASSERT(sizeof(((PaintCmd *)0)->clip_x0) == 4, "PaintCmd.clip_x0 size");
MW_ABI_ASSERT(offsetof(PaintCmd, clip_y0) == 16, "PaintCmd.clip_y0 offset");
MW_ABI_ASSERT(sizeof(((PaintCmd *)0)->clip_y0) == 4, "PaintCmd.clip_y0 size");
MW_ABI_ASSERT(offsetof(PaintCmd, clip_x1) == 20, "PaintCmd.clip_x1 offset");
MW_ABI_ASSERT(sizeof(((PaintCmd *)0)->clip_x1) == 4, "PaintCmd.clip_x1 size");
MW_ABI_ASSERT(offsetof(PaintCmd, clip_y1) == 24, "PaintCmd.clip_y1 offset");
MW_ABI_ASSERT(sizeof(((PaintCmd *)0)->clip_y1) == 4, "PaintCmd.clip_y1 size");
MW_ABI_ASSERT(offsetof(PaintCmd, x) == 28, "PaintCmd.x offset");
MW_ABI_ASSERT(sizeof(((PaintCmd *)0)->x) == 4, "PaintCmd.x size");
MW_ABI_ASSERT(offsetof(PaintCmd, y) == 32, "PaintCmd.y offset");
MW_ABI_ASSERT(sizeof(((PaintCmd *)0)->y) == 4, "PaintCmd.y size");
MW_ABI_ASSERT(offsetof(PaintCmd, w) == 36, "PaintCmd.w offset");
MW_ABI_ASSERT(sizeof(((PaintCmd *)0)->w) == 4, "PaintCmd.w size");
MW_ABI_ASSERT(offsetof(PaintCmd, h) == 40, "PaintCmd.h offset");
MW_ABI_ASSERT(sizeof(((PaintCmd *)0)->h) == 4, "PaintCmd.h size");
MW_ABI_ASSERT(offsetof(PaintCmd, color) == 44, "PaintCmd.color offset");
MW_ABI_ASSERT(sizeof(((PaintCmd *)0)->color) == 4, "PaintCmd.color size");
MW_ABI_ASSERT(offsetof(PaintCmd, color2) == 48, "PaintCmd.color2 offset");
MW_ABI_ASSERT(sizeof(((PaintCmd *)0)->color2) == 4, "PaintCmd.color2 size");
MW_ABI_ASSERT(offsetof(PaintCmd, radius) == 52, "PaintCmd.radius offset");
MW_ABI_ASSERT(sizeof(((PaintCmd *)0)->radius) == 4, "PaintCmd.radius size");
MW_ABI_ASSERT(offsetof(PaintCmd, src_off) == 56, "PaintCmd.src_off offset");
MW_ABI_ASSERT(sizeof(((PaintCmd *)0)->src_off) == 4, "PaintCmd.src_off size");
MW_ABI_ASSERT(offsetof(PaintCmd, src_pitch) == 60, "PaintCmd.src_pitch offset");
MW_ABI_ASSERT(sizeof(((PaintCmd *)0)->src_pitch) == 4, "PaintCmd.src_pitch size");
#endif

/* Last completed call on this thread, initially MW_TIER_NONE. */
mw_dispatch_tier mw_paint_pack_active_tier(void);
const char *mw_paint_pack_tier_name(void);
/* Tier named by MALLOW_CPU_TIER=avx512|avx2|base|scalar, else MW_TIER_NONE. Read once. */
mw_dispatch_tier mw_paint_pack_tier_cap(void);
#ifndef mw_dispatch_active_tier
#define mw_dispatch_active_tier mw_paint_pack_active_tier
#define mw_dispatch_tier_name mw_paint_pack_tier_name
#endif

#define MW_ABI_paint_pack_blend_over_rgba8 UINT64_C(0xdb88714347116d68)
void mw_paint_pack_auto_blend_over_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint32_t *ptr_src, size_t len_src, const PaintCmd * arg_cmd);
void mw_paint_pack_cpu_blend_over_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint32_t *ptr_src, size_t len_src, const PaintCmd * arg_cmd);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_paint_pack_select_blend_over_rgba8(mw_dispatch_tier best);
void mw_paint_pack_capped_blend_over_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint32_t *ptr_src, size_t len_src, const PaintCmd * arg_cmd, mw_dispatch_tier best);
/* Provide this fallback on architectures without a compiled tier. */
void mw_paint_pack_scalar_blend_over_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint32_t *ptr_src, size_t len_src, const PaintCmd * arg_cmd);

#define MW_ABI_paint_pack_fill_rect_rgba8 UINT64_C(0xee67f03aa44166dd)
void mw_paint_pack_auto_fill_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
void mw_paint_pack_cpu_fill_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_paint_pack_select_fill_rect_rgba8(mw_dispatch_tier best);
void mw_paint_pack_capped_fill_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd, mw_dispatch_tier best);
/* Provide this fallback on architectures without a compiled tier. */
void mw_paint_pack_scalar_fill_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);

#define MW_ABI_paint_pack_glyph_blit_rgba8 UINT64_C(0x90a0ca21753b5292)
void mw_paint_pack_auto_glyph_blit_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint8_t *ptr_mask, size_t len_mask, const PaintCmd * arg_cmd);
void mw_paint_pack_cpu_glyph_blit_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint8_t *ptr_mask, size_t len_mask, const PaintCmd * arg_cmd);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_paint_pack_select_glyph_blit_rgba8(mw_dispatch_tier best);
void mw_paint_pack_capped_glyph_blit_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint8_t *ptr_mask, size_t len_mask, const PaintCmd * arg_cmd, mw_dispatch_tier best);
/* Provide this fallback on architectures without a compiled tier. */
void mw_paint_pack_scalar_glyph_blit_rgba8(uint32_t *ptr_dst, size_t len_dst, const uint8_t *ptr_mask, size_t len_mask, const PaintCmd * arg_cmd);

#define MW_ABI_paint_pack_linear_grad_rgba8 UINT64_C(0x492ab8d201eb1b14)
void mw_paint_pack_auto_linear_grad_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
void mw_paint_pack_cpu_linear_grad_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_paint_pack_select_linear_grad_rgba8(mw_dispatch_tier best);
void mw_paint_pack_capped_linear_grad_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd, mw_dispatch_tier best);
/* Provide this fallback on architectures without a compiled tier. */
void mw_paint_pack_scalar_linear_grad_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);

#define MW_ABI_paint_pack_rounded_rect_rgba8 UINT64_C(0x4671b6122b60380b)
void mw_paint_pack_auto_rounded_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
void mw_paint_pack_cpu_rounded_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
/* Best supported CPU tier no faster than `best`, ignoring MALLOW_CPU_TIER. */
mw_dispatch_tier mw_paint_pack_select_rounded_rect_rgba8(mw_dispatch_tier best);
void mw_paint_pack_capped_rounded_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd, mw_dispatch_tier best);
/* Provide this fallback on architectures without a compiled tier. */
void mw_paint_pack_scalar_rounded_rect_rgba8(uint32_t *ptr_dst, size_t len_dst, const PaintCmd * arg_cmd);
#undef MW_ABI_ASSERT
#undef MW_ABI_ALIGNOF
#ifdef __cplusplus
}
#endif
