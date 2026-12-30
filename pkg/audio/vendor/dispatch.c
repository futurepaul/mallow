/*
 * Mallow pkg/audio runtime CPUID + XGETBV(0) dispatcher (zero-SIGILL graceful degradation).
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

#include "../include/mallow_audio.h"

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
    /* Encode xgetbv directly so baseline compilation without -mxsave works everywhere. */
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
        return MW_AUDIO_TIER_SCALAR;
    }

    mw_cpuid(1, 0, &eax, &ebx, &ecx, &edx);
    int has_fma     = (ecx & (1u << 12)) != 0;
    int has_osxsave = (ecx & (1u << 27)) != 0;
    int has_avx     = (ecx & (1u << 28)) != 0;
    if (!has_osxsave || !has_avx) {
        return MW_AUDIO_TIER_SCALAR;
    }

    uint64_t xcr0 = mw_xgetbv0();
    int os_ymm = (xcr0 & 0x06u) == 0x06u;
    int os_zmm = (xcr0 & 0xE6u) == 0xE6u;
    if (!os_ymm) {
        return MW_AUDIO_TIER_SCALAR;
    }
    if (max_leaf < 7) {
        return MW_AUDIO_TIER_BASE;
    }

    mw_cpuid(7, 0, &eax, &ebx, &ecx, &edx);
    int has_avx2     = (ebx & (1u << 5)) != 0;
    int has_bmi2     = (ebx & (1u << 8)) != 0;
    int has_avx512f  = (ebx & (1u << 16)) != 0;
    int has_avx512bw = (ebx & (1u << 30)) != 0;

    if (os_zmm && has_avx512f && has_avx512bw && has_bmi2 && has_avx2 && has_fma) {
        return MW_AUDIO_TIER_AVX512;
    }
    if (has_avx2 && has_fma && has_bmi2) {
        return MW_AUDIO_TIER_AVX2;
    }
    return MW_AUDIO_TIER_BASE;
}

#else

static uint32_t detect_hw_tier(void) {
    return MW_AUDIO_TIER_SCALAR;
}

#endif

/* --- Portable C11 Scalar Fallbacks (baseline -march=x86-64 safe) --- */

static void c_mix_scaled_f32(float *dst, size_t dst_len, const float *src, size_t src_len, float gain) {
    size_t n = dst_len < src_len ? dst_len : src_len;
    for (size_t i = 0; i < n; ++i) {
        dst[i] += src[i] * gain;
    }
}

static void c_mix_ducked_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                             const float *env, size_t env_len, float gain) {
    size_t n = dst_len < src_len ? dst_len : src_len;
    if (env_len < n) {
        n = env_len;
    }
    for (size_t i = 0; i < n; ++i) {
        dst[i] += src[i] * (env[i] * gain);
    }
}

static void c_clip_f32(float *dst, size_t dst_len, const float *src, size_t src_len, float lo, float hi) {
    size_t n = dst_len < src_len ? dst_len : src_len;
    for (size_t i = 0; i < n; ++i) {
        float x = src[i];
        float y = (x > lo) ? x : lo;
        dst[i] = (y < hi) ? y : hi;
    }
}

static float c_rms_sum_sq_f32(const float *src, size_t src_len) {
    float acc = 0.0f;
    for (size_t i = 0; i < src_len; ++i) {
        acc += src[i] * src[i];
    }
    return acc;
}

static void c_fir_convolve_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                               const float *ir, size_t ir_len) {
    if (dst_len == 0 || ir_len == 0 || src_len < dst_len || (src_len - dst_len) < (ir_len - 1)) {
        return;
    }
    for (size_t n = 0; n < dst_len; ++n) {
        float acc = 0.0f;
        for (size_t k = 0; k < ir_len; ++k) {
            acc += src[n + k] * ir[k];
        }
        dst[n] = acc;
    }
}

static atomic_uint g_cached_hw_tier = 0;
static atomic_uint g_cached_active_tier = 0;

uint32_t mw_audio_hw_tier(void) {
    unsigned int cached = atomic_load_explicit(&g_cached_hw_tier, memory_order_relaxed);
    if (cached != 0) {
        return (uint32_t)(cached - 1u);
    }
    uint32_t hw = detect_hw_tier();
    atomic_store_explicit(&g_cached_hw_tier, hw + 1u, memory_order_relaxed);
    return hw;
}

static uint32_t clamp_tier(uint32_t req, uint32_t hw) {
    if (req == MW_AUDIO_TIER_SCALAR) {
        return MW_AUDIO_TIER_SCALAR;
    }
    return req < hw ? req : hw;
}

static uint32_t resolve_active_tier(void) {
    uint32_t hw = mw_audio_hw_tier();
    const char *env = getenv("MALLOW_CPU_TIER");
    if (!env || env[0] == '\0' || strcmp(env, "auto") == 0) {
        return hw;
    }
    if (strcmp(env, "scalar") == 0) {
        return MW_AUDIO_TIER_SCALAR;
    }
    if (strcmp(env, "base") == 0) {
        return clamp_tier(MW_AUDIO_TIER_BASE, hw);
    }
    if (strcmp(env, "avx2") == 0) {
        return clamp_tier(MW_AUDIO_TIER_AVX2, hw);
    }
    if (strcmp(env, "avx512") == 0) {
        return clamp_tier(MW_AUDIO_TIER_AVX512, hw);
    }
    return hw;
}

uint32_t mw_audio_active_tier(void) {
    unsigned int cached = atomic_load_explicit(&g_cached_active_tier, memory_order_relaxed);
    if (cached != 0) {
        return (uint32_t)(cached - 1u);
    }
    uint32_t active = resolve_active_tier();
    atomic_store_explicit(&g_cached_active_tier, active + 1u, memory_order_relaxed);
    return active;
}

const char *mw_audio_tier_name(uint32_t tier) {
    switch (tier) {
        case MW_AUDIO_TIER_SCALAR: return "scalar";
        case MW_AUDIO_TIER_BASE:   return "base";
        case MW_AUDIO_TIER_AVX2:   return "avx2";
        case MW_AUDIO_TIER_AVX512: return "avx512";
        default:                   return "unknown";
    }
}

void mw_audio_mix_scaled_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                  float gain, uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_audio_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_AUDIO_TIER_AVX512:
            mw_audio_mix_scaled_f32_avx512(dst, dst_len, src, src_len, gain);
            return;
        case MW_AUDIO_TIER_AVX2:
            mw_audio_mix_scaled_f32_avx2(dst, dst_len, src, src_len, gain);
            return;
        case MW_AUDIO_TIER_BASE:
            mw_audio_mix_scaled_f32_base(dst, dst_len, src, src_len, gain);
            return;
        default:
            c_mix_scaled_f32(dst, dst_len, src, src_len, gain);
            return;
    }
#else
    (void)tier;
    c_mix_scaled_f32(dst, dst_len, src, src_len, gain);
#endif
}

void mw_audio_mix_ducked_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                  const float *env, size_t env_len, float gain, uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_audio_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_AUDIO_TIER_AVX512:
            mw_audio_mix_ducked_f32_avx512(dst, dst_len, src, src_len, env, env_len, gain);
            return;
        case MW_AUDIO_TIER_AVX2:
            mw_audio_mix_ducked_f32_avx2(dst, dst_len, src, src_len, env, env_len, gain);
            return;
        case MW_AUDIO_TIER_BASE:
            mw_audio_mix_ducked_f32_base(dst, dst_len, src, src_len, env, env_len, gain);
            return;
        default:
            c_mix_ducked_f32(dst, dst_len, src, src_len, env, env_len, gain);
            return;
    }
#else
    (void)tier;
    c_mix_ducked_f32(dst, dst_len, src, src_len, env, env_len, gain);
#endif
}

void mw_audio_clip_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                            float lo, float hi, uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_audio_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_AUDIO_TIER_AVX512:
            mw_audio_clip_f32_avx512(dst, dst_len, src, src_len, lo, hi);
            return;
        case MW_AUDIO_TIER_AVX2:
            mw_audio_clip_f32_avx2(dst, dst_len, src, src_len, lo, hi);
            return;
        case MW_AUDIO_TIER_BASE: {
            uint32_t lo_bits = 0, hi_bits = 0;
            memcpy(&lo_bits, &lo, sizeof(lo_bits));
            memcpy(&hi_bits, &hi, sizeof(hi_bits));
            mw_audio_clip_u32_base((uint32_t *)(void *)dst, dst_len, (const uint32_t *)(const void *)src, src_len,
                                   lo_bits, hi_bits);
            return;
        }
        default:
            c_clip_f32(dst, dst_len, src, src_len, lo, hi);
            return;
    }
#else
    (void)tier;
    c_clip_f32(dst, dst_len, src, src_len, lo, hi);
#endif
}

float mw_audio_rms_sum_sq_f32_tier(const float *src, size_t src_len, uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_audio_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_AUDIO_TIER_AVX512:
            return mw_audio_rms_sum_sq_f32_avx512(src, src_len);
        case MW_AUDIO_TIER_AVX2:
            return mw_audio_rms_sum_sq_f32_avx2(src, src_len);
        case MW_AUDIO_TIER_BASE:
            return mw_audio_rms_sum_sq_f32_base(src, src_len);
        default:
            return c_rms_sum_sq_f32(src, src_len);
    }
#else
    (void)tier;
    return c_rms_sum_sq_f32(src, src_len);
#endif
}

void mw_audio_fir_convolve_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                    const float *ir, size_t ir_len, uint32_t max_tier) {
    uint32_t tier = clamp_tier(max_tier, mw_audio_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_AUDIO_TIER_AVX512:
            mw_audio_fir_convolve_f32_avx512(dst, dst_len, src, src_len, ir, ir_len);
            return;
        case MW_AUDIO_TIER_AVX2:
            mw_audio_fir_convolve_f32_avx2(dst, dst_len, src, src_len, ir, ir_len);
            return;
        case MW_AUDIO_TIER_BASE:
            mw_audio_fir_convolve_f32_base(dst, dst_len, src, src_len, ir, ir_len);
            return;
        default:
            c_fir_convolve_f32(dst, dst_len, src, src_len, ir, ir_len);
            return;
    }
#else
    (void)tier;
    c_fir_convolve_f32(dst, dst_len, src, src_len, ir, ir_len);
#endif
}

void mw_audio_mix_scaled_f32(float *dst, size_t dst_len, const float *src, size_t src_len, float gain) {
    mw_audio_mix_scaled_f32_tier(dst, dst_len, src, src_len, gain, mw_audio_active_tier());
}

void mw_audio_mix_ducked_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                             const float *env, size_t env_len, float gain) {
    mw_audio_mix_ducked_f32_tier(dst, dst_len, src, src_len, env, env_len, gain, mw_audio_active_tier());
}

void mw_audio_clip_f32(float *dst, size_t dst_len, const float *src, size_t src_len, float lo, float hi) {
    mw_audio_clip_f32_tier(dst, dst_len, src, src_len, lo, hi, mw_audio_active_tier());
}

float mw_audio_rms_sum_sq_f32(const float *src, size_t src_len) {
    return mw_audio_rms_sum_sq_f32_tier(src, src_len, mw_audio_active_tier());
}

void mw_audio_fir_convolve_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                               const float *ir, size_t ir_len) {
    mw_audio_fir_convolve_f32_tier(dst, dst_len, src, src_len, ir, ir_len, mw_audio_active_tier());
}
