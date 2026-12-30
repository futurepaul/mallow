/*
 * Mallow pkg/bloom runtime CPUID + XGETBV(0) dispatcher (zero-SIGILL graceful degradation).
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

#include "../include/mallow_bloom.h"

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
        return MW_BLOOM_TIER_SCALAR;
    }

    mw_cpuid(1, 0, &eax, &ebx, &ecx, &edx);
    int has_fma     = (ecx & (1u << 12)) != 0;
    int has_osxsave = (ecx & (1u << 27)) != 0;
    int has_avx     = (ecx & (1u << 28)) != 0;
    if (!has_osxsave || !has_avx) {
        return MW_BLOOM_TIER_SCALAR;
    }

    uint64_t xcr0 = mw_xgetbv0();
    int os_ymm = (xcr0 & 0x06u) == 0x06u;
    int os_zmm = (xcr0 & 0xE6u) == 0xE6u;
    if (!os_ymm) {
        return MW_BLOOM_TIER_SCALAR;
    }
    if (max_leaf < 7) {
        return MW_BLOOM_TIER_BASE;
    }

    mw_cpuid(7, 0, &eax, &ebx, &ecx, &edx);
    int has_avx2     = (ebx & (1u << 5)) != 0;
    int has_bmi2     = (ebx & (1u << 8)) != 0;
    int has_avx512f  = (ebx & (1u << 16)) != 0;
    int has_avx512bw = (ebx & (1u << 30)) != 0;

    if (os_zmm && has_avx512f && has_avx512bw && has_bmi2 && has_avx2 && has_fma) {
        return MW_BLOOM_TIER_AVX512;
    }
    if (has_avx2 && has_fma && has_bmi2) {
        return MW_BLOOM_TIER_AVX2;
    }
    return MW_BLOOM_TIER_BASE;
}

#else

static uint32_t detect_hw_tier(void) {
    return MW_BLOOM_TIER_SCALAR;
}

#endif

/* --- Portable C11 Scalar Fallbacks (baseline -march=x86-64 safe) --- */

static void c_psf_h_b8_row_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                               uint64_t px_lo, uint64_t px_hi) {
    if (px_lo < 4 || px_hi <= px_lo || px_hi > 268435456ull) return;
    uint64_t f_lo = px_lo * 4u;
    uint64_t f_hi = px_hi * 4u;
    if (f_lo < 16 || f_hi <= f_lo || f_hi > dst_len || src_len < 32 || f_hi > src_len - 16) return;
    for (uint64_t i = f_lo; i < f_hi; ++i) {
        uint64_t b = i - 16u;
        float v = src[b] + src[b + 32u];
        v += (src[b + 4u] + src[b + 28u]) * 8.0f;
        v += (src[b + 8u] + src[b + 24u]) * 28.0f;
        v += (src[b + 12u] + src[b + 20u]) * 56.0f;
        v += src[b + 16u] * 70.0f;
        dst[i] = v * (1.0f / 256.0f);
    }
}

static void c_psf_v_b8_row_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                               uint64_t row_floats, uint64_t y) {
    if (y < 4 || row_floats == 0 || row_floats > dst_len || y > 65536 || row_floats > 65536) return;
    uint64_t r0 = (y - 4u) * row_floats;
    if (r0 + 9u * row_floats > src_len) return;
    const float *p0 = src + r0;
    const float *p1 = p0 + row_floats;
    const float *p2 = p1 + row_floats;
    const float *p3 = p2 + row_floats;
    const float *p4 = p3 + row_floats;
    const float *p5 = p4 + row_floats;
    const float *p6 = p5 + row_floats;
    const float *p7 = p6 + row_floats;
    const float *p8 = p7 + row_floats;
    for (uint64_t i = 0; i < row_floats; ++i) {
        float v = p0[i] + p8[i];
        v += (p1[i] + p7[i]) * 8.0f;
        v += (p2[i] + p6[i]) * 28.0f;
        v += (p3[i] + p5[i]) * 56.0f;
        v += p4[i] * 70.0f;
        dst[i] = v * (1.0f / 256.0f);
    }
}

static void c_psf_reduce_v_b9_row_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                      uint64_t row_floats, uint64_t y_out) {
    if (y_out < 2 || row_floats == 0 || row_floats > dst_len || y_out > 32768 || row_floats > 65536) return;
    uint64_t r0 = (y_out * 2u - 4u) * row_floats;
    if (r0 + 10u * row_floats > src_len) return;
    const float *p0 = src + r0;
    const float *p1 = p0 + row_floats;
    const float *p2 = p1 + row_floats;
    const float *p3 = p2 + row_floats;
    const float *p4 = p3 + row_floats;
    const float *p5 = p4 + row_floats;
    const float *p6 = p5 + row_floats;
    const float *p7 = p6 + row_floats;
    const float *p8 = p7 + row_floats;
    const float *p9 = p8 + row_floats;
    for (uint64_t i = 0; i < row_floats; ++i) {
        float v = p0[i] + p9[i];
        v += (p1[i] + p8[i]) * 9.0f;
        v += (p2[i] + p7[i]) * 36.0f;
        v += (p3[i] + p6[i]) * 84.0f;
        v += (p4[i] + p5[i]) * 126.0f;
        dst[i] = v * (1.0f / 512.0f);
    }
}

static void c_blend_lerp_rgba_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                  float k_rgb, float k_a) {
    if (dst_len > src_len) return;
    for (size_t i = 0; i < dst_len; ++i) {
        float k = ((i & 3u) == 3u) ? k_a : k_rgb;
        dst[i] += (src[i] - dst[i]) * k;
    }
}

static void c_expand_tap13_row_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                   uint64_t row_floats, uint64_t y_out, float k_rgb, float k_a) {
    if (y_out < 4 || row_floats < 20 || row_floats > 65536 || (row_floats & 3u) != 0 || dst_len < 32) return;
    uint64_t vy = y_out >> 1;
    if (vy < 2 || vy > 32768) return;
    uint64_t b0 = (vy - 2u) * row_floats;
    uint64_t b1 = (vy - 1u) * row_floats;
    uint64_t b2 = vy * row_floats;
    uint64_t b3 = (vy + 1u) * row_floats;
    if (y_out & 1u) {
        b0 = (vy + 2u) * row_floats;
        b1 = (vy + 1u) * row_floats;
        b2 = vy * row_floats;
        b3 = (vy - 1u) * row_floats;
    }
    if (b0 > src_len || b1 > src_len || b2 > src_len || b3 > src_len) return;
    uint64_t lim_i = row_floats - 16u;
    uint64_t d_off = 16u;
    for (uint64_t i = 0; i < lim_i; ++i) {
        if (b0 + 17u > src_len || b1 + 17u > src_len || b2 + 17u > src_len || b3 + 17u > src_len || d_off + 5u > dst_len) {
            break;
        }
        float k = ((i & 3u) == 3u) ? k_a : k_rgb;
        float vc = src[b0 + 8u] * 3.0f + src[b1 + 8u] * 34.0f + src[b2 + 8u] * 38.0f + src[b3 + 8u] * 17.0f;
        float r1m1 = src[b1 + 4u], r2m1 = src[b2 + 4u], r3m1 = src[b3 + 4u];
        float r1p1 = src[b1 + 12u], r2p1 = src[b2 + 12u], r3p1 = src[b3 + 12u];
        float v0 = (src[b0 + 4u] + src[b1] + src[b2] * 3.0f + r1m1 * 24.0f + r2m1 * 34.0f
                    + (r3m1 + r1p1) * 9.0f + r2p1 * 17.0f + r3p1 * 2.0f + vc) * (1.0f / 192.0f);
        float v1 = (src[b0 + 12u] + src[b1 + 16u] + src[b2 + 16u] * 3.0f + r1p1 * 24.0f + r2p1 * 34.0f
                    + (r3p1 + r1m1) * 9.0f + r2m1 * 17.0f + r3m1 * 2.0f + vc) * (1.0f / 192.0f);
        dst[d_off] += (v0 - dst[d_off]) * k;
        dst[d_off + 4u] += (v1 - dst[d_off + 4u]) * k;
        ++b0; ++b1; ++b2; ++b3;
        ++d_off;
        if ((i & 3u) == 3u) d_off += 4u;
    }
}

static atomic_uint g_cached_hw_tier = 0;
static atomic_uint g_cached_active_tier = 0;

uint32_t mw_bloom_hw_tier(void) {
    unsigned int cached = atomic_load_explicit(&g_cached_hw_tier, memory_order_relaxed);
    if (cached != 0) {
        return (uint32_t)(cached - 1u);
    }
    uint32_t hw = detect_hw_tier();
    atomic_store_explicit(&g_cached_hw_tier, hw + 1u, memory_order_relaxed);
    return hw;
}

static uint32_t clamp_tier(uint32_t req, uint32_t hw) {
    if (req == MW_BLOOM_TIER_SCALAR) {
        return MW_BLOOM_TIER_SCALAR;
    }
    return req < hw ? req : hw;
}

static uint32_t resolve_active_tier(void) {
    uint32_t hw = mw_bloom_hw_tier();
    const char *env = getenv("MALLOW_CPU_TIER");
    if (!env || env[0] == '\0' || strcmp(env, "auto") == 0) {
        return hw;
    }
    if (strcmp(env, "scalar") == 0) {
        return MW_BLOOM_TIER_SCALAR;
    }
    if (strcmp(env, "base") == 0) {
        return clamp_tier(MW_BLOOM_TIER_BASE, hw);
    }
    if (strcmp(env, "avx2") == 0) {
        return clamp_tier(MW_BLOOM_TIER_AVX2, hw);
    }
    if (strcmp(env, "avx512") == 0) {
        return clamp_tier(MW_BLOOM_TIER_AVX512, hw);
    }
    return hw;
}

uint32_t mw_bloom_active_tier(void) {
    unsigned int cached = atomic_load_explicit(&g_cached_active_tier, memory_order_relaxed);
    if (cached != 0) {
        return (uint32_t)(cached - 1u);
    }
    uint32_t active = resolve_active_tier();
    atomic_store_explicit(&g_cached_active_tier, active + 1u, memory_order_relaxed);
    return active;
}

const char *mw_bloom_tier_name(uint32_t tier) {
    switch (tier) {
        case MW_BLOOM_TIER_SCALAR: return "scalar";
        case MW_BLOOM_TIER_BASE:   return "base";
        case MW_BLOOM_TIER_AVX2:   return "avx2";
        case MW_BLOOM_TIER_AVX512: return "avx512";
        default:                   return "unknown";
    }
}

void mw_bloom_psf_h_b8_row_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                    uint64_t px_lo, uint64_t px_hi, uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_bloom_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_BLOOM_TIER_AVX512:
            mw_bloom_psf_h_b8_row_f32_avx512(dst, dst_len, src, src_len, px_lo, px_hi);
            return;
        case MW_BLOOM_TIER_AVX2:
            mw_bloom_psf_h_b8_row_f32_avx2(dst, dst_len, src, src_len, px_lo, px_hi);
            return;
        case MW_BLOOM_TIER_BASE:
            mw_bloom_psf_h_b8_row_f32_base(dst, dst_len, src, src_len, px_lo, px_hi);
            return;
        default:
            c_psf_h_b8_row_f32(dst, dst_len, src, src_len, px_lo, px_hi);
            return;
    }
#else
    (void)tier;
    c_psf_h_b8_row_f32(dst, dst_len, src, src_len, px_lo, px_hi);
#endif
}

void mw_bloom_psf_v_b8_row_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                    uint64_t row_floats, uint64_t y, uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_bloom_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_BLOOM_TIER_AVX512:
            mw_bloom_psf_v_b8_row_f32_avx512(dst, dst_len, src, src_len, row_floats, y);
            return;
        case MW_BLOOM_TIER_AVX2:
            mw_bloom_psf_v_b8_row_f32_avx2(dst, dst_len, src, src_len, row_floats, y);
            return;
        case MW_BLOOM_TIER_BASE:
            mw_bloom_psf_v_b8_row_f32_base(dst, dst_len, src, src_len, row_floats, y);
            return;
        default:
            c_psf_v_b8_row_f32(dst, dst_len, src, src_len, row_floats, y);
            return;
    }
#else
    (void)tier;
    c_psf_v_b8_row_f32(dst, dst_len, src, src_len, row_floats, y);
#endif
}

void mw_bloom_psf_reduce_v_b9_row_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                           uint64_t row_floats, uint64_t y_out, uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_bloom_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_BLOOM_TIER_AVX512:
            mw_bloom_psf_reduce_v_b9_row_f32_avx512(dst, dst_len, src, src_len, row_floats, y_out);
            return;
        case MW_BLOOM_TIER_AVX2:
            mw_bloom_psf_reduce_v_b9_row_f32_avx2(dst, dst_len, src, src_len, row_floats, y_out);
            return;
        case MW_BLOOM_TIER_BASE:
            mw_bloom_psf_reduce_v_b9_row_f32_base(dst, dst_len, src, src_len, row_floats, y_out);
            return;
        default:
            c_psf_reduce_v_b9_row_f32(dst, dst_len, src, src_len, row_floats, y_out);
            return;
    }
#else
    (void)tier;
    c_psf_reduce_v_b9_row_f32(dst, dst_len, src, src_len, row_floats, y_out);
#endif
}

void mw_bloom_blend_lerp_rgba_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                       float k_rgb, float k_a, uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_bloom_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_BLOOM_TIER_AVX512:
            mw_bloom_blend_lerp_rgba_f32_avx512(dst, dst_len, src, src_len, k_rgb, k_a);
            return;
        case MW_BLOOM_TIER_AVX2:
            mw_bloom_blend_lerp_rgba_f32_avx2(dst, dst_len, src, src_len, k_rgb, k_a);
            return;
        case MW_BLOOM_TIER_BASE:
            mw_bloom_blend_lerp_rgba_f32_base(dst, dst_len, src, src_len, k_rgb, k_a);
            return;
        default:
            c_blend_lerp_rgba_f32(dst, dst_len, src, src_len, k_rgb, k_a);
            return;
    }
#else
    (void)tier;
    c_blend_lerp_rgba_f32(dst, dst_len, src, src_len, k_rgb, k_a);
#endif
}

void mw_bloom_expand_tap13_row_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                        uint64_t row_floats, uint64_t y_out, float k_rgb, float k_a,
                                        uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_bloom_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_BLOOM_TIER_AVX512:
            mw_bloom_expand_tap13_row_f32_avx512(dst, dst_len, src, src_len, row_floats, y_out, k_rgb, k_a);
            return;
        case MW_BLOOM_TIER_AVX2:
            mw_bloom_expand_tap13_row_f32_avx2(dst, dst_len, src, src_len, row_floats, y_out, k_rgb, k_a);
            return;
        case MW_BLOOM_TIER_BASE:
            mw_bloom_expand_tap13_row_f32_base(dst, dst_len, src, src_len, row_floats, y_out, k_rgb, k_a);
            return;
        default:
            c_expand_tap13_row_f32(dst, dst_len, src, src_len, row_floats, y_out, k_rgb, k_a);
            return;
    }
#else
    (void)tier;
    c_expand_tap13_row_f32(dst, dst_len, src, src_len, row_floats, y_out, k_rgb, k_a);
#endif
}

void mw_bloom_psf_h_b8_row_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                               uint64_t px_lo, uint64_t px_hi) {
    mw_bloom_psf_h_b8_row_f32_tier(dst, dst_len, src, src_len, px_lo, px_hi, mw_bloom_active_tier());
}

void mw_bloom_psf_v_b8_row_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                               uint64_t row_floats, uint64_t y) {
    mw_bloom_psf_v_b8_row_f32_tier(dst, dst_len, src, src_len, row_floats, y, mw_bloom_active_tier());
}

void mw_bloom_psf_reduce_v_b9_row_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                      uint64_t row_floats, uint64_t y_out) {
    mw_bloom_psf_reduce_v_b9_row_f32_tier(dst, dst_len, src, src_len, row_floats, y_out, mw_bloom_active_tier());
}

void mw_bloom_blend_lerp_rgba_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                  float k_rgb, float k_a) {
    mw_bloom_blend_lerp_rgba_f32_tier(dst, dst_len, src, src_len, k_rgb, k_a, mw_bloom_active_tier());
}

void mw_bloom_expand_tap13_row_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                   uint64_t row_floats, uint64_t y_out, float k_rgb, float k_a) {
    mw_bloom_expand_tap13_row_f32_tier(dst, dst_len, src, src_len, row_floats, y_out, k_rgb, k_a,
                                       mw_bloom_active_tier());
}
