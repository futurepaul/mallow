/*
 * Mallow pkg/cinema runtime CPUID + XGETBV(0) dispatcher (zero-SIGILL graceful degradation).
 *
 * Tier hierarchy:
 *   x86_64: AVX-512 (F+BW+BMI2+AVX2+FMA+OS ZMM)
 *        -> AVX2    (AVX2+FMA+BMI2+OS YMM)
 *        -> Base    (AVX1 scalar Lean-verified kernels, zero AVX2/FMA/BMI2/AVX-512)
 *        -> Scalar  (baseline -march=x86-64 SSE2 C11 fallback for pre-AVX CPUs)
 *   other:  Portable C11 scalar fallback
 *
 * Override via environment variable: MALLOW_CPU_TIER=scalar|base|avx2|avx512|auto
 */
#include <math.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "../include/mallow_cinema.h"

#if defined(__x86_64__) || defined(_M_X64)

static inline void mw_cpuid(uint32_t leaf, uint32_t subleaf,
                            uint32_t *eax, uint32_t *ebx,
                            uint32_t *ecx, uint32_t *edx) {
    uint32_t a, b, c, d;
    __asm__ __volatile__(
        "cpuid"
        : "=a"(a), "=b"(b), "=c"(c), "=d"(d)
        : "a"(leaf), "c"(subleaf)
    );
    *eax = a;
    *ebx = b;
    *ecx = c;
    *edx = d;
}

static inline uint64_t mw_xgetbv0(void) {
    uint32_t eax = 0, edx = 0;
    __asm__ __volatile__(
        ".byte 0x0f, 0x01, 0xd0"
        : "=a"(eax), "=d"(edx)
        : "c"(0u)
    );
    return ((uint64_t)edx << 32) | (uint64_t)eax;
}

static uint32_t detect_hw_tier(void) {
    uint32_t eax = 0, ebx = 0, ecx = 0, edx = 0;
    mw_cpuid(0, 0, &eax, &ebx, &ecx, &edx);
    uint32_t max_leaf = eax;
    if (max_leaf < 1) return MW_CINEMA_TIER_SCALAR;

    mw_cpuid(1, 0, &eax, &ebx, &ecx, &edx);
    int has_fma     = (ecx & (1u << 12)) != 0;
    int has_osxsave = (ecx & (1u << 27)) != 0;
    int has_avx     = (ecx & (1u << 28)) != 0;
    if (!has_osxsave || !has_avx) return MW_CINEMA_TIER_SCALAR;

    uint64_t xcr0 = mw_xgetbv0();
    int os_ymm = (xcr0 & 0x06u) == 0x06u;
    int os_zmm = (xcr0 & 0xE6u) == 0xE6u;
    if (!os_ymm) return MW_CINEMA_TIER_SCALAR;
    if (max_leaf < 7) return MW_CINEMA_TIER_BASE;

    mw_cpuid(7, 0, &eax, &ebx, &ecx, &edx);
    int has_avx2     = (ebx & (1u << 5)) != 0;
    int has_bmi2     = (ebx & (1u << 8)) != 0;
    int has_avx512f  = (ebx & (1u << 16)) != 0;
    int has_avx512bw = (ebx & (1u << 30)) != 0;

    if (os_zmm && has_avx512f && has_avx512bw && has_bmi2 && has_avx2 && has_fma) {
        return MW_CINEMA_TIER_AVX512;
    }
    if (has_avx2 && has_fma && has_bmi2) {
        return MW_CINEMA_TIER_AVX2;
    }
    return MW_CINEMA_TIER_BASE;
}

#else

static uint32_t detect_hw_tier(void) {
    return MW_CINEMA_TIER_SCALAR;
}

#endif

/* --- Portable C11 Scalar Fallbacks (baseline -march=x86-64 SSE2 safe) --- */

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

static void c_cinema_encode_srgb_f32(float *dst, size_t dst_len, const float *src, size_t src_len) {
    size_t n = dst_len < src_len ? dst_len : src_len;
    for (size_t i = 0; i < n; ++i) dst[i] = c_encode_srgb_scalar(src[i]);
}

static void c_cinema_grade_vig_srgb_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                        const float *glow, size_t glow_len, const float *gain, size_t gain_len) {
    size_t n = dst_len;
    if (src_len < n) n = src_len;
    if (glow_len < n) n = glow_len;
    if (gain_len < n) n = gain_len;
    for (size_t i = 0; i < n; ++i) {
        dst[i] = c_encode_srgb_scalar((src[i] + glow[i]) * gain[i]);
    }
}

static void c_cinema_grain_dither_row_f32(float *dst_grain, size_t grain_len, float *dst_dith, size_t dith_len,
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

static void c_cinema_load_bgra_srgb_f32(float *dst_rgba, size_t dst_len, const uint32_t *src_bgra, size_t src_len,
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

static atomic_uint g_cached_hw_tier = 0;
static atomic_uint g_cached_active_tier = 0;

uint32_t mw_cinema_hw_tier(void) {
    unsigned int cached = atomic_load_explicit(&g_cached_hw_tier, memory_order_relaxed);
    if (cached != 0) return (uint32_t)(cached - 1u);
    uint32_t hw = detect_hw_tier();
    atomic_store_explicit(&g_cached_hw_tier, hw + 1u, memory_order_relaxed);
    return hw;
}

static uint32_t clamp_tier(uint32_t req, uint32_t hw) {
    if (req == MW_CINEMA_TIER_SCALAR) return MW_CINEMA_TIER_SCALAR;
    return req < hw ? req : hw;
}

static uint32_t resolve_active_tier(void) {
    uint32_t hw = mw_cinema_hw_tier();
    const char *env = getenv("MALLOW_CPU_TIER");
    if (!env || env[0] == '\0' || strcmp(env, "auto") == 0) return hw;
    if (strcmp(env, "scalar") == 0) return MW_CINEMA_TIER_SCALAR;
    if (strcmp(env, "base") == 0) return clamp_tier(MW_CINEMA_TIER_BASE, hw);
    if (strcmp(env, "avx2") == 0) return clamp_tier(MW_CINEMA_TIER_AVX2, hw);
    if (strcmp(env, "avx512") == 0) return clamp_tier(MW_CINEMA_TIER_AVX512, hw);
    return hw;
}

uint32_t mw_cinema_active_tier(void) {
    unsigned int cached = atomic_load_explicit(&g_cached_active_tier, memory_order_relaxed);
    if (cached != 0) return (uint32_t)(cached - 1u);
    uint32_t active = resolve_active_tier();
    atomic_store_explicit(&g_cached_active_tier, active + 1u, memory_order_relaxed);
    return active;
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

void mw_cinema_encode_srgb_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                    uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_cinema_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_CINEMA_TIER_AVX512: mw_cinema_encode_srgb_f32_avx512(dst, dst_len, src, src_len); return;
        case MW_CINEMA_TIER_AVX2:   mw_cinema_encode_srgb_f32_avx2(dst, dst_len, src, src_len); return;
        case MW_CINEMA_TIER_BASE:   mw_cinema_encode_srgb_f32_base(dst, dst_len, src, src_len); return;
        default:                    c_cinema_encode_srgb_f32(dst, dst_len, src, src_len); return;
    }
#else
    (void)tier;
    c_cinema_encode_srgb_f32(dst, dst_len, src, src_len);
#endif
}

void mw_cinema_grade_vig_srgb_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                       const float *glow, size_t glow_len, const float *gain, size_t gain_len,
                                       uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_cinema_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_CINEMA_TIER_AVX512:
            mw_cinema_grade_vig_srgb_f32_avx512(dst, dst_len, src, src_len, glow, glow_len, gain, gain_len);
            return;
        case MW_CINEMA_TIER_AVX2:
            mw_cinema_grade_vig_srgb_f32_avx2(dst, dst_len, src, src_len, glow, glow_len, gain, gain_len);
            return;
        case MW_CINEMA_TIER_BASE:
            mw_cinema_grade_vig_srgb_f32_base(dst, dst_len, src, src_len, glow, glow_len, gain, gain_len);
            return;
        default:
            c_cinema_grade_vig_srgb_f32(dst, dst_len, src, src_len, glow, glow_len, gain, gain_len);
            return;
    }
#else
    (void)tier;
    c_cinema_grade_vig_srgb_f32(dst, dst_len, src, src_len, glow, glow_len, gain, gain_len);
#endif
}

void mw_cinema_grain_dither_row_f32_tier(float *dst_grain, size_t grain_len, float *dst_dith, size_t dith_len,
                                         uint32_t hy_a0, uint32_t hy_a1, uint32_t hy_b0, uint32_t hy_b1,
                                         uint32_t hy_d0, uint32_t hy_d1, uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_cinema_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_CINEMA_TIER_AVX512:
            mw_cinema_grain_dither_row_f32_avx512(dst_grain, grain_len, dst_dith, dith_len,
                                                  hy_a0, hy_a1, hy_b0, hy_b1, hy_d0, hy_d1);
            return;
        case MW_CINEMA_TIER_AVX2:
            mw_cinema_grain_dither_row_f32_avx2(dst_grain, grain_len, dst_dith, dith_len,
                                                hy_a0, hy_a1, hy_b0, hy_b1, hy_d0, hy_d1);
            return;
        case MW_CINEMA_TIER_BASE:
            mw_cinema_grain_dither_row_f32_base(dst_grain, grain_len, dst_dith, dith_len,
                                                hy_a0, hy_a1, hy_b0, hy_b1, hy_d0, hy_d1);
            return;
        default:
            c_cinema_grain_dither_row_f32(dst_grain, grain_len, dst_dith, dith_len,
                                          hy_a0, hy_a1, hy_b0, hy_b1, hy_d0, hy_d1);
            return;
    }
#else
    (void)tier;
    c_cinema_grain_dither_row_f32(dst_grain, grain_len, dst_dith, dith_len,
                                  hy_a0, hy_a1, hy_b0, hy_b1, hy_d0, hy_d1);
#endif
}

void mw_cinema_load_bgra_srgb_f32_tier(float *dst_rgba, size_t dst_len, const uint32_t *src_bgra, size_t src_len,
                                       const float *srgb_lut, size_t lut_len, uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_cinema_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_CINEMA_TIER_AVX512:
            mw_cinema_load_bgra_srgb_f32_avx512(dst_rgba, dst_len, src_bgra, src_len, srgb_lut, lut_len);
            return;
        case MW_CINEMA_TIER_AVX2:
            mw_cinema_load_bgra_srgb_f32_avx2(dst_rgba, dst_len, src_bgra, src_len, srgb_lut, lut_len);
            return;
        case MW_CINEMA_TIER_BASE:
            mw_cinema_load_bgra_srgb_f32_base(dst_rgba, dst_len, src_bgra, src_len, srgb_lut, lut_len);
            return;
        default:
            c_cinema_load_bgra_srgb_f32(dst_rgba, dst_len, src_bgra, src_len, srgb_lut, lut_len);
            return;
    }
#else
    (void)tier;
    c_cinema_load_bgra_srgb_f32(dst_rgba, dst_len, src_bgra, src_len, srgb_lut, lut_len);
#endif
}

void mw_cinema_encode_srgb_f32(float *dst, size_t dst_len, const float *src, size_t src_len) {
    mw_cinema_encode_srgb_f32_tier(dst, dst_len, src, src_len, mw_cinema_active_tier());
}

void mw_cinema_grade_vig_srgb_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                  const float *glow, size_t glow_len, const float *gain, size_t gain_len) {
    mw_cinema_grade_vig_srgb_f32_tier(dst, dst_len, src, src_len, glow, glow_len, gain, gain_len,
                                      mw_cinema_active_tier());
}

void mw_cinema_grain_dither_row_f32(float *dst_grain, size_t grain_len, float *dst_dith, size_t dith_len,
                                    uint32_t hy_a0, uint32_t hy_a1, uint32_t hy_b0, uint32_t hy_b1,
                                    uint32_t hy_d0, uint32_t hy_d1) {
    mw_cinema_grain_dither_row_f32_tier(dst_grain, grain_len, dst_dith, dith_len,
                                        hy_a0, hy_a1, hy_b0, hy_b1, hy_d0, hy_d1,
                                        mw_cinema_active_tier());
}

void mw_cinema_load_bgra_srgb_f32(float *dst_rgba, size_t dst_len, const uint32_t *src_bgra, size_t src_len,
                                  const float *srgb_lut, size_t lut_len) {
    mw_cinema_load_bgra_srgb_f32_tier(dst_rgba, dst_len, src_bgra, src_len, srgb_lut, lut_len,
                                      mw_cinema_active_tier());
}
