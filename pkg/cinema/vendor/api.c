/*
 * pkg/cinema C API over the dispatcher that `mallow pack` generates.
 *
 * cinema_pack_dispatch.c detects the CPU and calls the kernels. This file translates
 * the public tier numbers and supplies the C fallbacks.
 *
 * MALLOW_CPU_TIER=scalar|base|avx2|avx512|auto can only lower the detected tier.
 */
#include <math.h>
#include <string.h>

#include "../include/mallow_cinema.h"
#include "cinema_pack.h"

/* --- The `scalar` tiers in pack.tiers --- */

static inline float c_encode_srgb_scalar(float x) {
    float c = x > 0.0f ? (x < 1.0f ? x : 1.0f) : 0.0f;
    if (c < 0.0031308f) return c * 12.92f;
    float s = sqrtf(sqrtf(c));
    float p = -0.0719658426f * s + 0.376334839f;
    p = p * s - 0.865389785f;
    p = p * s + 1.17733616f;
    p = p * s - 1.13820809f;
    p = p * s + 1.45586885f;
    p = p * s + 0.124537033f;
    p = p * s - 0.0585134138f;
    return p > 0.0f ? (p < 1.0f ? p : 1.0f) : 0.0f;
}

static inline float c_noise_row(uint32_t x, uint32_t hy) {
    uint32_t t = x + hy;
    t = (t ^ (t >> 16)) * 0x7feb352du;
    t = (t ^ (t >> 15)) * 0x846ca68bu;
    return (float)((t ^ (t >> 16)) >> 8) * (1.0f / 16777216.0f);
}

void mw_cinema_encode_srgb_f32_scalar(float *dst, size_t dst_len, const float *src, size_t src_len) {
    size_t n = dst_len < src_len ? dst_len : src_len;
    for (size_t i = 0; i < n; ++i) dst[i] = c_encode_srgb_scalar(src[i]);
}

void mw_cinema_grade_vig_srgb_f32_scalar(float *dst, size_t dst_len, const float *src, size_t src_len,
                                         const float *glow, size_t glow_len, const float *gain, size_t gain_len) {
    size_t n = dst_len;
    if (src_len < n) n = src_len;
    if (glow_len < n) n = glow_len;
    if (gain_len < n) n = gain_len;
    for (size_t i = 0; i < n; ++i) {
        dst[i] = c_encode_srgb_scalar((src[i] + glow[i]) * gain[i]);
    }
}

void mw_cinema_grain_dither_row_f32_scalar(float *dst_grain, size_t grain_len, float *dst_dith, size_t dith_len,
                                           uint32_t hy_a0, uint32_t hy_a1, uint32_t hy_b0, uint32_t hy_b1,
                                           uint32_t hy_d0, uint32_t hy_d1) {
    size_t n = grain_len < dith_len ? grain_len : dith_len;
    for (size_t i = 0; i < n; ++i) {
        uint32_t x = (uint32_t)i;
        float fine = c_noise_row(x, hy_a0) + c_noise_row(x, hy_a1) - 1.0f;
        float clump = c_noise_row(x, hy_b0) + c_noise_row(x + 1u, hy_b0)
                    + c_noise_row(x, hy_b1) + c_noise_row(x + 1u, hy_b1);
        dst_grain[i] = fine * 0.75f + (clump * 0.5f - 1.0f) * 1.05f;
        dst_dith[i] = (c_noise_row(x, hy_d0) - c_noise_row(x, hy_d1)) * (1.0f / 255.0f);
    }
}

void mw_cinema_load_bgra_srgb_f32_scalar(float *dst_rgba, size_t dst_len, const uint32_t *src_bgra, size_t src_len,
                                         const float *srgb_lut, size_t lut_len) {
    if (lut_len < 256) return;
    size_t n = src_len;
    size_t max_px = dst_len >> 2;
    if (max_px < n) n = max_px;
    for (size_t i = 0; i < n; ++i) {
        uint32_t px = src_bgra[i];
        dst_rgba[4 * i + 0] = srgb_lut[(px >> 16) & 255u];
        dst_rgba[4 * i + 1] = srgb_lut[(px >> 8) & 255u];
        dst_rgba[4 * i + 2] = srgb_lut[px & 255u];
        dst_rgba[4 * i + 3] = (float)((px >> 24) & 255u) * (1.0f / 255.0f);
    }
}

/* --- Tier numbers --- */

static mw_dispatch_tier cap_for(uint32_t max_tier) {
    switch (max_tier) {
        case MW_CINEMA_TIER_SCALAR: return MW_TIER_SCALAR;
        case MW_CINEMA_TIER_BASE:   return MW_TIER_BASE;
        case MW_CINEMA_TIER_AVX2:   return MW_TIER_AVX2;
        default:                    return MW_TIER_NONE;
    }
}

static uint32_t public_tier(mw_dispatch_tier tier) {
    switch (tier) {
        case MW_TIER_AVX512: return MW_CINEMA_TIER_AVX512;
        case MW_TIER_AVX2:   return MW_CINEMA_TIER_AVX2;
        case MW_TIER_BASE:   return MW_CINEMA_TIER_BASE;
        default:             return MW_CINEMA_TIER_SCALAR;
    }
}

/* Every kernel of a tier needs the same CPU features, so one stands for all. */
uint32_t mw_cinema_hw_tier(void) {
    return public_tier(mw_cinema_pack_select_encode_srgb_f32(MW_TIER_NONE));
}

uint32_t mw_cinema_active_tier(void) {
    return public_tier(mw_cinema_pack_select_encode_srgb_f32(mw_cinema_pack_tier_cap()));
}

const char *mw_cinema_tier_name(uint32_t tier) {
    switch (tier) {
        case MW_CINEMA_TIER_SCALAR: return "scalar";
        case MW_CINEMA_TIER_BASE:   return "base";
        case MW_CINEMA_TIER_AVX2:   return "avx2";
        case MW_CINEMA_TIER_AVX512: return "avx512";
        case MW_CINEMA_TIER_GPU:    return "gpu";
        default:                    return "unknown";
    }
}

/* --- Best CPU tier, and explicit tiers limited to what the CPU supports --- */

void mw_cinema_encode_srgb_f32(float *dst, size_t dst_len, const float *src, size_t src_len) {
    mw_cinema_pack_cpu_encode_srgb_f32(dst, dst_len, src, src_len);
}
void mw_cinema_encode_srgb_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                    uint32_t max_tier) {
    mw_cinema_pack_capped_encode_srgb_f32(dst, dst_len, src, src_len, cap_for(max_tier));
}

void mw_cinema_grade_vig_srgb_f32(float *dst, size_t dst_len, const float *src, size_t src_len, const float *glow,
                                  size_t glow_len, const float *gain, size_t gain_len) {
    mw_cinema_pack_cpu_grade_vig_srgb_f32(dst, dst_len, src, src_len, glow, glow_len, gain, gain_len);
}
void mw_cinema_grade_vig_srgb_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                       const float *glow, size_t glow_len, const float *gain, size_t gain_len,
                                       uint32_t max_tier) {
    mw_cinema_pack_capped_grade_vig_srgb_f32(dst, dst_len, src, src_len, glow, glow_len, gain, gain_len,
                                             cap_for(max_tier));
}

void mw_cinema_grain_dither_row_f32(float *dst_grain, size_t grain_len, float *dst_dith, size_t dith_len,
                                    uint32_t hy_a0, uint32_t hy_a1, uint32_t hy_b0, uint32_t hy_b1, uint32_t hy_d0,
                                    uint32_t hy_d1) {
    mw_cinema_pack_cpu_grain_dither_row_f32(dst_grain, grain_len, dst_dith, dith_len, hy_a0, hy_a1, hy_b0, hy_b1,
                                            hy_d0, hy_d1);
}
void mw_cinema_grain_dither_row_f32_tier(float *dst_grain, size_t grain_len, float *dst_dith, size_t dith_len,
                                         uint32_t hy_a0, uint32_t hy_a1, uint32_t hy_b0, uint32_t hy_b1,
                                         uint32_t hy_d0, uint32_t hy_d1, uint32_t max_tier) {
    mw_cinema_pack_capped_grain_dither_row_f32(dst_grain, grain_len, dst_dith, dith_len, hy_a0, hy_a1, hy_b0, hy_b1,
                                               hy_d0, hy_d1, cap_for(max_tier));
}

void mw_cinema_load_bgra_srgb_f32(float *dst_rgba, size_t dst_len, const uint32_t *src_bgra, size_t src_len,
                                  const float *srgb_lut, size_t lut_len) {
    mw_cinema_pack_cpu_load_bgra_srgb_f32(dst_rgba, dst_len, src_bgra, src_len, srgb_lut, lut_len);
}
void mw_cinema_load_bgra_srgb_f32_tier(float *dst_rgba, size_t dst_len, const uint32_t *src_bgra, size_t src_len,
                                       const float *srgb_lut, size_t lut_len, uint32_t max_tier) {
    mw_cinema_pack_capped_load_bgra_srgb_f32(dst_rgba, dst_len, src_bgra, src_len, srgb_lut, lut_len,
                                             cap_for(max_tier));
}

/*
 * --- GPU pipelines for callers that hold slices. 0 means nothing ran. ---
 *
 * `cfg` holds the fields of the C struct in order, as 32-bit words.
 */

int mw_cinema_post_bgra_gpu_checked(uint32_t *bgra, size_t bgra_len, const float *srgb_lut, size_t lut_len,
                                    const uint32_t *cfg, size_t cfg_len) {
    mw_cinema_post_cfg_t c;
    if (cfg_len != sizeof(c) / sizeof(*cfg) || lut_len < 256) return 0;
    memcpy(&c, cfg, sizeof(c));
    if ((uint64_t)c.width * c.height > bgra_len) return 0;
    return mw_cinema_post_bgra_gpu((uint8_t *)bgra, srgb_lut, &c);
}

int mw_cinema_develop_plate_gpu_checked(float *dst, size_t dst_len, const float *src, size_t src_len,
                                        const uint32_t *cfg, size_t cfg_len) {
    mw_cinema_develop_cfg_t c;
    if (cfg_len != sizeof(c) / sizeof(*cfg)) return 0;
    memcpy(&c, cfg, sizeof(c));
    uint64_t pixels = (uint64_t)c.width * c.height;
    if (pixels > dst_len / 4 || pixels > src_len / 4) return 0;
    return mw_cinema_develop_plate_gpu(dst, src, &c);
}
