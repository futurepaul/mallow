/*
 * Mallow pkg/blur runtime CPUID + XGETBV(0) dispatcher (zero-SIGILL graceful degradation).
 *
 * Tier hierarchy:
 *   x86_64: AVX-512 (F+BW+BMI2+AVX2+FMA+OS ZMM)
 *        -> AVX2    (AVX2+FMA+BMI2+OS YMM)
 *        -> Base    (AVX1 scalar Lean-verified kernels, zero AVX2/FMA/BMI2/AVX-512)
 *        -> Scalar  (baseline -march=x86-64 SSE2 C11 fallback for pre-AVX CPUs)
 *   other:  Portable C11 scalar fallback
 *
 * Override via environment variable: MALLOW_CPU_TIER=scalar|base|avx2|avx512|auto
 * Any requested tier is safely clamped to hardware capabilities (never SIGILLs).
 */
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "../include/mallow_blur.h"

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
    if (max_leaf < 1) {
        return MW_BLUR_TIER_SCALAR;
    }

    mw_cpuid(1, 0, &eax, &ebx, &ecx, &edx);
    int has_fma     = (ecx & (1u << 12)) != 0;
    int has_osxsave = (ecx & (1u << 27)) != 0;
    int has_avx     = (ecx & (1u << 28)) != 0;
    if (!has_osxsave || !has_avx) {
        return MW_BLUR_TIER_SCALAR;
    }

    uint64_t xcr0 = mw_xgetbv0();
    int os_ymm = (xcr0 & 0x06u) == 0x06u;
    int os_zmm = (xcr0 & 0xE6u) == 0xE6u;
    if (!os_ymm) {
        return MW_BLUR_TIER_SCALAR;
    }
    if (max_leaf < 7) {
        return MW_BLUR_TIER_BASE;
    }

    mw_cpuid(7, 0, &eax, &ebx, &ecx, &edx);
    int has_avx2     = (ebx & (1u << 5)) != 0;
    int has_bmi2     = (ebx & (1u << 8)) != 0;
    int has_avx512f  = (ebx & (1u << 16)) != 0;
    int has_avx512bw = (ebx & (1u << 30)) != 0;

    if (os_zmm && has_avx512f && has_avx512bw && has_bmi2 && has_avx2 && has_fma) {
        return MW_BLUR_TIER_AVX512;
    }
    if (has_avx2 && has_fma && has_bmi2) {
        return MW_BLUR_TIER_AVX2;
    }
    return MW_BLUR_TIER_BASE;
}

#else

static uint32_t detect_hw_tier(void) {
    return MW_BLUR_TIER_SCALAR;
}

#endif

/* --- Portable C11 Scalar Fallbacks (baseline -march=x86-64 safe) --- */

static void c_blur_h_mid_rgba_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                  const float *weights, size_t weights_len,
                                  uint64_t mid_lo, uint64_t mid_hi, uint64_t radius) {
    if (mid_lo >= mid_hi || weights_len < 1 || radius >= weights_len || mid_lo < radius) {
        return;
    }
    if (mid_hi > 0x10000000ull || radius > 0x10000000ull) {
        return;
    }
    uint64_t f_lo = mid_lo * 4u;
    uint64_t f_hi = mid_hi * 4u;
    uint64_t r4 = radius * 4u;
    if (f_lo < r4 || f_hi > dst_len || src_len < r4 || f_hi > src_len - r4) {
        return;
    }
    float w0 = weights[0];
    for (uint64_t i = f_lo; i + 4u <= f_hi; i += 4u) {
        float c0 = src[i] * w0;
        float c1 = src[i + 1u] * w0;
        float c2 = src[i + 2u] * w0;
        float c3 = src[i + 3u] * w0;
        for (uint64_t j = 1; j <= radius; ++j) {
            uint64_t lo = i - j * 4u;
            uint64_t hi = i + j * 4u;
            float wj = weights[j];
            c0 += (src[lo] + src[hi]) * wj;
            c1 += (src[lo + 1u] + src[hi + 1u]) * wj;
            c2 += (src[lo + 2u] + src[hi + 2u]) * wj;
            c3 += (src[lo + 3u] + src[hi + 3u]) * wj;
        }
        dst[i] = c0;
        dst[i + 1u] = c1;
        dst[i + 2u] = c2;
        dst[i + 3u] = c3;
    }
}

static void c_blur_v_mid_rgba_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                  const float *weights, size_t weights_len,
                                  uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi, uint64_t radius) {
    if (x_lo >= x_hi || weights_len < 1 || radius >= weights_len || y < radius) {
        return;
    }
    if (row_floats == 0 || row_floats > 0x40000000ull || x_hi > 0x10000000ull ||
        y > 0x10000000ull || radius > 0x10000000ull) {
        return;
    }
    uint64_t fx_lo = x_lo * 4u;
    uint64_t fx_hi = x_hi * 4u;
    if (fx_hi > row_floats) {
        return;
    }
    uint64_t y_base = y * row_floats;
    uint64_t y_hi_base = (y + radius) * row_floats;
    uint64_t mid_start = y_base + fx_lo;
    uint64_t mid_end = y_base + fx_hi;
    if (mid_start >= mid_end || mid_end > dst_len || mid_end > src_len ||
        y_hi_base > src_len || src_len - y_hi_base < fx_hi) {
        return;
    }
    float w0 = weights[0];
    for (uint64_t idx = mid_start; idx + 4u <= mid_end; idx += 4u) {
        float c0 = src[idx] * w0;
        float c1 = src[idx + 1u] * w0;
        float c2 = src[idx + 2u] * w0;
        float c3 = src[idx + 3u] * w0;
        for (uint64_t j = 1; j <= radius; ++j) {
            uint64_t ra = idx - j * row_floats;
            uint64_t rb = idx + j * row_floats;
            float wj = weights[j];
            c0 += (src[ra] + src[rb]) * wj;
            c1 += (src[ra + 1u] + src[rb + 1u]) * wj;
            c2 += (src[ra + 2u] + src[rb + 2u]) * wj;
            c3 += (src[ra + 3u] + src[rb + 3u]) * wj;
        }
        dst[idx] = c0;
        dst[idx + 1u] = c1;
        dst[idx + 2u] = c2;
        dst[idx + 3u] = c3;
    }
}

static atomic_uint g_cached_hw_tier = 0;
static atomic_uint g_cached_active_tier = 0;

uint32_t mw_blur_hw_tier(void) {
    unsigned int cached = atomic_load_explicit(&g_cached_hw_tier, memory_order_relaxed);
    if (cached != 0) {
        return (uint32_t)(cached - 1u);
    }
    uint32_t hw = detect_hw_tier();
    atomic_store_explicit(&g_cached_hw_tier, hw + 1u, memory_order_relaxed);
    return hw;
}

static uint32_t clamp_tier(uint32_t req, uint32_t hw) {
    if (req == MW_BLUR_TIER_SCALAR) {
        return MW_BLUR_TIER_SCALAR;
    }
    return req < hw ? req : hw;
}

static uint32_t resolve_active_tier(void) {
    uint32_t hw = mw_blur_hw_tier();
    const char *env = getenv("MALLOW_CPU_TIER");
    if (!env || env[0] == '\0' || strcmp(env, "auto") == 0) {
        return hw;
    }
    if (strcmp(env, "scalar") == 0) {
        return MW_BLUR_TIER_SCALAR;
    }
    if (strcmp(env, "base") == 0) {
        return clamp_tier(MW_BLUR_TIER_BASE, hw);
    }
    if (strcmp(env, "avx2") == 0) {
        return clamp_tier(MW_BLUR_TIER_AVX2, hw);
    }
    if (strcmp(env, "avx512") == 0) {
        return clamp_tier(MW_BLUR_TIER_AVX512, hw);
    }
    return hw;
}

uint32_t mw_blur_active_tier(void) {
    unsigned int cached = atomic_load_explicit(&g_cached_active_tier, memory_order_relaxed);
    if (cached != 0) {
        return (uint32_t)(cached - 1u);
    }
    uint32_t active = resolve_active_tier();
    atomic_store_explicit(&g_cached_active_tier, active + 1u, memory_order_relaxed);
    return active;
}

const char *mw_blur_tier_name(uint32_t tier) {
    switch (tier) {
        case MW_BLUR_TIER_SCALAR: return "scalar";
        case MW_BLUR_TIER_BASE:   return "base";
        case MW_BLUR_TIER_AVX2:   return "avx2";
        case MW_BLUR_TIER_AVX512: return "avx512";
        default:                  return "unknown";
    }
}

void mw_blur_h_mid_rgba_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                 const float *weights, size_t weights_len,
                                 uint64_t mid_lo, uint64_t mid_hi, uint64_t radius, uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_blur_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_BLUR_TIER_AVX512:
            mw_blur_h_mid_rgba_f32_avx512(dst, dst_len, src, src_len, weights, weights_len, mid_lo, mid_hi, radius);
            return;
        case MW_BLUR_TIER_AVX2:
            mw_blur_h_mid_rgba_f32_avx2(dst, dst_len, src, src_len, weights, weights_len, mid_lo, mid_hi, radius);
            return;
        case MW_BLUR_TIER_BASE:
            mw_blur_h_mid_rgba_f32_base(dst, dst_len, src, src_len, weights, weights_len, mid_lo, mid_hi, radius);
            return;
        default:
            c_blur_h_mid_rgba_f32(dst, dst_len, src, src_len, weights, weights_len, mid_lo, mid_hi, radius);
            return;
    }
#else
    (void)tier;
    c_blur_h_mid_rgba_f32(dst, dst_len, src, src_len, weights, weights_len, mid_lo, mid_hi, radius);
#endif
}

void mw_blur_h_mid_rgba_f32_fma_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                     const float *weights, size_t weights_len,
                                     uint64_t mid_lo, uint64_t mid_hi, uint64_t radius, uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_blur_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_BLUR_TIER_AVX512:
            mw_blur_h_mid_rgba_f32_fma_avx512(dst, dst_len, src, src_len, weights, weights_len, mid_lo, mid_hi, radius);
            return;
        case MW_BLUR_TIER_AVX2:
            mw_blur_h_mid_rgba_f32_fma_avx2(dst, dst_len, src, src_len, weights, weights_len, mid_lo, mid_hi, radius);
            return;
        case MW_BLUR_TIER_BASE:
            mw_blur_h_mid_rgba_f32_base(dst, dst_len, src, src_len, weights, weights_len, mid_lo, mid_hi, radius);
            return;
        default:
            c_blur_h_mid_rgba_f32(dst, dst_len, src, src_len, weights, weights_len, mid_lo, mid_hi, radius);
            return;
    }
#else
    (void)tier;
    c_blur_h_mid_rgba_f32(dst, dst_len, src, src_len, weights, weights_len, mid_lo, mid_hi, radius);
#endif
}

void mw_blur_v_mid_rgba_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                 const float *weights, size_t weights_len,
                                 uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi,
                                 uint64_t radius, uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_blur_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_BLUR_TIER_AVX512:
            mw_blur_v_mid_rgba_f32_avx512(dst, dst_len, src, src_len, weights, weights_len,
                                          row_floats, y, x_lo, x_hi, radius);
            return;
        case MW_BLUR_TIER_AVX2:
            mw_blur_v_mid_rgba_f32_avx2(dst, dst_len, src, src_len, weights, weights_len,
                                        row_floats, y, x_lo, x_hi, radius);
            return;
        case MW_BLUR_TIER_BASE:
            mw_blur_v_mid_rgba_f32_base(dst, dst_len, src, src_len, weights, weights_len,
                                        row_floats, y, x_lo, x_hi, radius);
            return;
        default:
            c_blur_v_mid_rgba_f32(dst, dst_len, src, src_len, weights, weights_len,
                                  row_floats, y, x_lo, x_hi, radius);
            return;
    }
#else
    (void)tier;
    c_blur_v_mid_rgba_f32(dst, dst_len, src, src_len, weights, weights_len,
                          row_floats, y, x_lo, x_hi, radius);
#endif
}

void mw_blur_v_mid_rgba_f32_fma_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                     const float *weights, size_t weights_len,
                                     uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi,
                                     uint64_t radius, uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_blur_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_BLUR_TIER_AVX512:
            mw_blur_v_mid_rgba_f32_fma_avx512(dst, dst_len, src, src_len, weights, weights_len,
                                              row_floats, y, x_lo, x_hi, radius);
            return;
        case MW_BLUR_TIER_AVX2:
            mw_blur_v_mid_rgba_f32_fma_avx2(dst, dst_len, src, src_len, weights, weights_len,
                                            row_floats, y, x_lo, x_hi, radius);
            return;
        case MW_BLUR_TIER_BASE:
            mw_blur_v_mid_rgba_f32_base(dst, dst_len, src, src_len, weights, weights_len,
                                        row_floats, y, x_lo, x_hi, radius);
            return;
        default:
            c_blur_v_mid_rgba_f32(dst, dst_len, src, src_len, weights, weights_len,
                                  row_floats, y, x_lo, x_hi, radius);
            return;
    }
#else
    (void)tier;
    c_blur_v_mid_rgba_f32(dst, dst_len, src, src_len, weights, weights_len,
                          row_floats, y, x_lo, x_hi, radius);
#endif
}

void mw_blur_h_mid_rgba_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                            const float *weights, size_t weights_len,
                            uint64_t mid_lo, uint64_t mid_hi, uint64_t radius) {
    mw_blur_h_mid_rgba_f32_tier(dst, dst_len, src, src_len, weights, weights_len,
                                mid_lo, mid_hi, radius, mw_blur_active_tier());
}

void mw_blur_h_mid_rgba_f32_fma(float *dst, size_t dst_len, const float *src, size_t src_len,
                                const float *weights, size_t weights_len,
                                uint64_t mid_lo, uint64_t mid_hi, uint64_t radius) {
    mw_blur_h_mid_rgba_f32_fma_tier(dst, dst_len, src, src_len, weights, weights_len,
                                    mid_lo, mid_hi, radius, mw_blur_active_tier());
}

void mw_blur_v_mid_rgba_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                            const float *weights, size_t weights_len,
                            uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi, uint64_t radius) {
    mw_blur_v_mid_rgba_f32_tier(dst, dst_len, src, src_len, weights, weights_len,
                                row_floats, y, x_lo, x_hi, radius, mw_blur_active_tier());
}

void mw_blur_v_mid_rgba_f32_fma(float *dst, size_t dst_len, const float *src, size_t src_len,
                                const float *weights, size_t weights_len,
                                uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi, uint64_t radius) {
    mw_blur_v_mid_rgba_f32_fma_tier(dst, dst_len, src, src_len, weights, weights_len,
                                    row_floats, y, x_lo, x_hi, radius, mw_blur_active_tier());
}
