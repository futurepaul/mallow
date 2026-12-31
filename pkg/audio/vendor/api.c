/*
 * pkg/audio C API over the dispatcher that `mallow pack` generates.
 *
 * audio_pack_dispatch.c detects the CPU and calls the kernels. This file translates
 * the public tier numbers and supplies the C fallbacks and the GPU runners.
 *
 * MALLOW_CPU_TIER=scalar|base|avx2|avx512|auto can only lower the detected tier.
 */
#include <stdatomic.h>

#include "../include/mallow_audio.h"
#include "audio_pack.h"

/* --- The `scalar` tiers in pack.tiers --- */

void mw_audio_mix_scaled_f32_scalar(float *dst, size_t dst_len, const float *src, size_t src_len, float gain) {
    size_t n = dst_len < src_len ? dst_len : src_len;
    for (size_t i = 0; i < n; ++i) {
        dst[i] += src[i] * gain;
    }
}

void mw_audio_mix_ducked_f32_scalar(float *dst, size_t dst_len, const float *src, size_t src_len,
                                    const float *env, size_t env_len, float gain) {
    size_t n = dst_len < src_len ? dst_len : src_len;
    if (env_len < n) {
        n = env_len;
    }
    for (size_t i = 0; i < n; ++i) {
        dst[i] += src[i] * (env[i] * gain);
    }
}

void mw_audio_clip_f32_scalar(float *dst, size_t dst_len, const float *src, size_t src_len, float lo, float hi) {
    size_t n = dst_len < src_len ? dst_len : src_len;
    for (size_t i = 0; i < n; ++i) {
        float x = src[i];
        float y = (x > lo) ? x : lo;
        dst[i] = (y < hi) ? y : hi;
    }
}

float mw_audio_rms_sum_sq_f32_scalar(const float *src, size_t src_len) {
    float acc = 0.0f;
    for (size_t i = 0; i < src_len; ++i) {
        acc += src[i] * src[i];
    }
    return acc;
}

void mw_audio_fir_convolve_f32_scalar(float *dst, size_t dst_len, const float *src, size_t src_len,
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

/* --- Tier numbers --- */

static mw_dispatch_tier cap_for(uint32_t max_tier) {
    switch (max_tier) {
        case MW_AUDIO_TIER_SCALAR: return MW_TIER_SCALAR;
        case MW_AUDIO_TIER_BASE:   return MW_TIER_BASE;
        case MW_AUDIO_TIER_AVX2:   return MW_TIER_AVX2;
        default:                   return MW_TIER_NONE;
    }
}

static uint32_t public_tier(mw_dispatch_tier tier) {
    switch (tier) {
        case MW_TIER_AVX512: return MW_AUDIO_TIER_AVX512;
        case MW_TIER_AVX2:   return MW_AUDIO_TIER_AVX2;
        case MW_TIER_BASE:   return MW_AUDIO_TIER_BASE;
        default:             return MW_AUDIO_TIER_SCALAR;
    }
}

/* Every kernel of a tier needs the same CPU features, so one stands for all. */
uint32_t mw_audio_hw_tier(void) {
    return public_tier(mw_audio_pack_select_mix_scaled_f32(MW_TIER_NONE));
}

uint32_t mw_audio_active_tier(void) {
    return public_tier(mw_audio_pack_select_mix_scaled_f32(mw_audio_pack_tier_cap()));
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

/* --- Best CPU tier, and explicit tiers limited to what the CPU supports --- */

void mw_audio_mix_scaled_f32(float *dst, size_t dst_len, const float *src, size_t src_len, float gain) {
    mw_audio_pack_cpu_mix_scaled_f32(dst, dst_len, src, src_len, gain);
}
void mw_audio_mix_scaled_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len, float gain,
                                  uint32_t max_tier) {
    mw_audio_pack_capped_mix_scaled_f32(dst, dst_len, src, src_len, gain, cap_for(max_tier));
}

void mw_audio_mix_ducked_f32(float *dst, size_t dst_len, const float *src, size_t src_len, const float *env,
                             size_t env_len, float gain) {
    mw_audio_pack_cpu_mix_ducked_f32(dst, dst_len, src, src_len, env, env_len, gain);
}
void mw_audio_mix_ducked_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len, const float *env,
                                  size_t env_len, float gain, uint32_t max_tier) {
    mw_audio_pack_capped_mix_ducked_f32(dst, dst_len, src, src_len, env, env_len, gain, cap_for(max_tier));
}

void mw_audio_clip_f32(float *dst, size_t dst_len, const float *src, size_t src_len, float lo, float hi) {
    mw_audio_pack_cpu_clip_f32(dst, dst_len, src, src_len, lo, hi);
}
void mw_audio_clip_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len, float lo, float hi,
                            uint32_t max_tier) {
    mw_audio_pack_capped_clip_f32(dst, dst_len, src, src_len, lo, hi, cap_for(max_tier));
}

float mw_audio_rms_sum_sq_f32(const float *src, size_t src_len) {
    return mw_audio_pack_cpu_rms_sum_sq_f32(src, src_len);
}
float mw_audio_rms_sum_sq_f32_tier(const float *src, size_t src_len, uint32_t max_tier) {
    return mw_audio_pack_capped_rms_sum_sq_f32(src, src_len, cap_for(max_tier));
}

void mw_audio_fir_convolve_f32(float *dst, size_t dst_len, const float *src, size_t src_len, const float *ir,
                               size_t ir_len) {
    mw_audio_pack_cpu_fir_convolve_f32(dst, dst_len, src, src_len, ir, ir_len);
}
void mw_audio_fir_convolve_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len, const float *ir,
                                    size_t ir_len, uint32_t max_tier) {
    mw_audio_pack_capped_fir_convolve_f32(dst, dst_len, src, src_len, ir, ir_len, cap_for(max_tier));
}

/*
 * --- GPU when it can take the call, else the best CPU tier ---
 *
 * The dispatcher skips the runner when a buffer that its kernel reads 16 bytes at
 * a time is not 16-byte aligned. A runner that returns false has changed nothing.
 */

/* The kernels index with u32 and round up to whole workgroups. */
#define MW_GPU_MAX_FLOATS 0x3FFFFFFFu

static size_t min_len(size_t a, size_t b) {
    return a < b ? a : b;
}

static bool gpu_mix_scaled(float *dst, size_t dst_len, const float *src, size_t src_len, float gain) {
    size_t n = min_len(dst_len, src_len);
    return n <= MW_GPU_MAX_FLOATS && mw_audio_mix_scaled_f32_gpu(dst, src, (uint32_t)n, gain);
}

static bool gpu_mix_ducked(float *dst, size_t dst_len, const float *src, size_t src_len,
                           const float *env, size_t env_len, float gain) {
    size_t n = min_len(min_len(dst_len, src_len), env_len);
    return n <= MW_GPU_MAX_FLOATS && mw_audio_mix_ducked_f32_gpu(dst, src, env, (uint32_t)n, gain);
}

static bool gpu_clip(float *dst, size_t dst_len, const float *src, size_t src_len, float lo, float hi) {
    size_t n = min_len(dst_len, src_len);
    return n <= MW_GPU_MAX_FLOATS && mw_audio_clip_f32_gpu(dst, src, (uint32_t)n, lo, hi);
}

static bool gpu_rms_sum_sq(const float *src, size_t src_len, float *result) {
    return src_len <= MW_GPU_MAX_FLOATS && mw_audio_rms_sum_sq_f32_gpu(src, (uint32_t)src_len, result);
}

static bool gpu_fir_convolve(float *dst, size_t dst_len, const float *src, size_t src_len,
                             const float *ir, size_t ir_len) {
    if (dst_len > MW_GPU_MAX_FLOATS || src_len > MW_GPU_MAX_FLOATS || ir_len > MW_GPU_MAX_FLOATS) return false;
    return mw_audio_fir_convolve_f32_gpu(dst, src, (uint32_t)src_len, ir, (uint32_t)ir_len, (uint32_t)dst_len);
}

static void register_gpu(void) {
    static atomic_bool done;
    if (atomic_load_explicit(&done, memory_order_acquire)) return;
    mw_audio_pack_gpu_mix_scaled_f32_register(gpu_mix_scaled);
    mw_audio_pack_gpu_mix_ducked_f32_register(gpu_mix_ducked);
    mw_audio_pack_gpu_clip_f32_register(gpu_clip);
    mw_audio_pack_gpu_rms_sum_sq_f32_register(gpu_rms_sum_sq);
    mw_audio_pack_gpu_fir_convolve_f32_register(gpu_fir_convolve);
    atomic_store_explicit(&done, true, memory_order_release);
}

void mw_audio_mix_scaled_f32_auto(float *dst, size_t dst_len, const float *src, size_t src_len, float gain) {
    register_gpu();
    mw_audio_pack_auto_mix_scaled_f32(dst, dst_len, src, src_len, gain);
}

void mw_audio_mix_ducked_f32_auto(float *dst, size_t dst_len, const float *src, size_t src_len, const float *env,
                                  size_t env_len, float gain) {
    register_gpu();
    mw_audio_pack_auto_mix_ducked_f32(dst, dst_len, src, src_len, env, env_len, gain);
}

void mw_audio_clip_f32_auto(float *dst, size_t dst_len, const float *src, size_t src_len, float lo, float hi) {
    register_gpu();
    mw_audio_pack_auto_clip_f32(dst, dst_len, src, src_len, lo, hi);
}

float mw_audio_rms_sum_sq_f32_auto(const float *src, size_t src_len) {
    register_gpu();
    return mw_audio_pack_auto_rms_sum_sq_f32(src, src_len);
}

void mw_audio_fir_convolve_f32_auto(float *dst, size_t dst_len, const float *src, size_t src_len, const float *ir,
                                    size_t ir_len) {
    register_gpu();
    mw_audio_pack_auto_fir_convolve_f32(dst, dst_len, src, src_len, ir, ir_len);
}
