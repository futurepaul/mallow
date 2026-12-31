/* Mallow standard library: pkg/cinema multi-tier zero-SIGILL C11 + NVIDIA PTX GPU header. */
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

enum {
    MW_CINEMA_TIER_SCALAR = 0,
    MW_CINEMA_TIER_BASE   = 1,
    MW_CINEMA_TIER_AVX2   = 2,
    MW_CINEMA_TIER_AVX512 = 3,
    MW_CINEMA_TIER_GPU    = 4,
};

/* Dispatched CPU entrypoints (CPUID + XGETBV(0) checked; never SIGILLs). */
extern void mw_cinema_encode_srgb_f32(float *dst, size_t dst_len, const float *src, size_t src_len);
extern void mw_cinema_grade_vig_srgb_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                         const float *glow, size_t glow_len, const float *gain, size_t gain_len);
extern void mw_cinema_grain_dither_row_f32(float *dst_grain, size_t grain_len, float *dst_dith, size_t dith_len,
                                           uint32_t hy_a0, uint32_t hy_a1, uint32_t hy_b0, uint32_t hy_b1,
                                           uint32_t hy_d0, uint32_t hy_d1);
extern void mw_cinema_load_bgra_srgb_f32(float *dst_rgba, size_t dst_len, const uint32_t *src_bgra, size_t src_len,
                                         const float *srgb_lut, size_t lut_len);

/* Checked per-tier CPU entrypoints (clamped safely to hardware CPUID; never SIGILLs). */
extern void mw_cinema_encode_srgb_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                           uint32_t max_tier);
extern void mw_cinema_grade_vig_srgb_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                              const float *glow, size_t glow_len, const float *gain, size_t gain_len,
                                              uint32_t max_tier);
extern void mw_cinema_grain_dither_row_f32_tier(float *dst_grain, size_t grain_len, float *dst_dith, size_t dith_len,
                                                uint32_t hy_a0, uint32_t hy_a1, uint32_t hy_b0, uint32_t hy_b1,
                                                uint32_t hy_d0, uint32_t hy_d1, uint32_t max_tier);
extern void mw_cinema_load_bgra_srgb_f32_tier(float *dst_rgba, size_t dst_len, const uint32_t *src_bgra, size_t src_len,
                                              const float *srgb_lut, size_t lut_len, uint32_t max_tier);

/* CPU tier introspection. */
extern uint32_t mw_cinema_active_tier(void);
extern uint32_t mw_cinema_hw_tier(void);
extern const char *mw_cinema_tier_name(uint32_t tier);

/*
 * Resident-VRAM Lean-4 PTX-certified GPU CinemaGrade pipelines (lazy dlopen("libcuda.so.1")).
 * Returns 1 on GPU execution, 0 if GPU unavailable or MALLOW_GPU=0 (caller falls back to CPU SIMD).
 */
typedef struct {
    uint32_t width;
    uint32_t height;
    float th;
    float knee;
    float inv_4k;
    float hth;
    float hknee;
    float inv_4hk;
    float sigma_core;
    float sigma_tail;
    float falloff;
    float bloom;
    float halation;
    float ca;
    float amb_u;
    float amb_v;
    float inv_r2;
    float amb_r;
    float amb_g;
    float amb_b;
    float grain_amt;
    uint32_t grain_a;
    uint32_t grain_b;
    uint32_t has_glow;
    uint32_t sep_hal;
} mw_cinema_post_cfg_t;

typedef struct {
    uint32_t width;
    uint32_t height;
    float th;
    float knee;
    float inv_4k;
    float hth;
    float hknee;
    float inv_4hk;
    float sigma_core;
    float sigma_tail;
    float falloff;
    float contrast;
    float bloom;
    float halation;
    float amb_u;
    float amb_v;
    float inv_r2;
    float amb_r;
    float amb_g;
    float amb_b;
    uint32_t has_glow;
    uint32_t sep_hal;
} mw_cinema_develop_cfg_t;

extern int mw_cinema_gpu_available(void);
extern const char *mw_cinema_gpu_device_name(void);
extern int mw_cinema_post_bgra_gpu(uint8_t *bgra_inout, const float *srgb_lut_256, const mw_cinema_post_cfg_t *cfg);
extern int mw_cinema_develop_plate_gpu(float *dst_rgba, const float *src_rgba, const mw_cinema_develop_cfg_t *cfg);

/*
 * Length-checked forms of the GPU entry points above, for slices. `cfg` holds the struct fields in
 * order as 32-bit words. Return 0 without touching the output if a slice has the wrong length.
 */
extern int mw_cinema_post_bgra_gpu_checked(uint32_t *bgra, size_t bgra_len, const float *srgb_lut, size_t lut_len,
                                           const uint32_t *cfg, size_t cfg_len);
extern int mw_cinema_develop_plate_gpu_checked(float *dst, size_t dst_len, const float *src, size_t src_len,
                                               const uint32_t *cfg, size_t cfg_len);

/* Direct Lean-verified CPU tier kernels (call only after checking CPUID/arch). */
#if defined(__x86_64__) || defined(_M_X64)
extern void mw_cinema_encode_srgb_f32_avx512(float *dst, size_t dst_len, const float *src, size_t src_len);
extern void mw_cinema_grade_vig_srgb_f32_avx512(float *dst, size_t dst_len, const float *src, size_t src_len,
                                                const float *glow, size_t glow_len, const float *gain, size_t gain_len);
extern void mw_cinema_grain_dither_row_f32_avx512(float *dst_grain, size_t grain_len, float *dst_dith, size_t dith_len,
                                                  uint32_t hy_a0, uint32_t hy_a1, uint32_t hy_b0, uint32_t hy_b1,
                                                  uint32_t hy_d0, uint32_t hy_d1);
extern void mw_cinema_load_bgra_srgb_f32_avx512(float *dst_rgba, size_t dst_len, const uint32_t *src_bgra, size_t src_len,
                                                const float *srgb_lut, size_t lut_len);

extern void mw_cinema_encode_srgb_f32_avx2(float *dst, size_t dst_len, const float *src, size_t src_len);
extern void mw_cinema_grade_vig_srgb_f32_avx2(float *dst, size_t dst_len, const float *src, size_t src_len,
                                              const float *glow, size_t glow_len, const float *gain, size_t gain_len);
extern void mw_cinema_grain_dither_row_f32_avx2(float *dst_grain, size_t grain_len, float *dst_dith, size_t dith_len,
                                                uint32_t hy_a0, uint32_t hy_a1, uint32_t hy_b0, uint32_t hy_b1,
                                                uint32_t hy_d0, uint32_t hy_d1);
extern void mw_cinema_load_bgra_srgb_f32_avx2(float *dst_rgba, size_t dst_len, const uint32_t *src_bgra, size_t src_len,
                                              const float *srgb_lut, size_t lut_len);

extern void mw_cinema_encode_srgb_f32_base(float *dst, size_t dst_len, const float *src, size_t src_len);
extern void mw_cinema_grade_vig_srgb_f32_base(float *dst, size_t dst_len, const float *src, size_t src_len,
                                              const float *glow, size_t glow_len, const float *gain, size_t gain_len);
extern void mw_cinema_grain_dither_row_f32_base(float *dst_grain, size_t grain_len, float *dst_dith, size_t dith_len,
                                                uint32_t hy_a0, uint32_t hy_a1, uint32_t hy_b0, uint32_t hy_b1,
                                                uint32_t hy_d0, uint32_t hy_d1);
extern void mw_cinema_load_bgra_srgb_f32_base(float *dst_rgba, size_t dst_len, const uint32_t *src_bgra, size_t src_len,
                                              const float *srgb_lut, size_t lut_len);
#endif

#undef MW_ABI_ASSERT
#ifdef __cplusplus
}
#endif
