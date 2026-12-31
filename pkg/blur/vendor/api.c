/*
 * pkg/blur C API over the dispatcher that `mallow pack` generates.
 *
 * blur_pack_dispatch.c detects the CPU and calls the kernels. This file translates
 * the public tier numbers and supplies the C fallbacks.
 *
 * MALLOW_CPU_TIER=scalar|base|avx2|avx512|auto can only lower the detected tier.
 */
#include "../include/mallow_blur.h"
#include "blur_pack.h"

/* --- The `scalar` tiers in pack.tiers --- */

void mw_blur_h_mid_rgba_f32_scalar(float *dst, size_t dst_len, const float *src, size_t src_len,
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

void mw_blur_v_mid_rgba_f32_scalar(float *dst, size_t dst_len, const float *src, size_t src_len,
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

/* No FMA here, so the FMA entry points round like the exact ones. */
void mw_blur_h_mid_rgba_f32_fma_scalar(float *dst, size_t dst_len, const float *src, size_t src_len,
                                       const float *weights, size_t weights_len, uint64_t mid_lo, uint64_t mid_hi,
                                       uint64_t radius) {
    mw_blur_h_mid_rgba_f32_scalar(dst, dst_len, src, src_len, weights, weights_len, mid_lo, mid_hi, radius);
}

void mw_blur_v_mid_rgba_f32_fma_scalar(float *dst, size_t dst_len, const float *src, size_t src_len,
                                       const float *weights, size_t weights_len, uint64_t row_floats, uint64_t y,
                                       uint64_t x_lo, uint64_t x_hi, uint64_t radius) {
    mw_blur_v_mid_rgba_f32_scalar(dst, dst_len, src, src_len, weights, weights_len, row_floats, y, x_lo, x_hi,
                                  radius);
}

/* --- Tier numbers --- */

static mw_dispatch_tier cap_for(uint32_t max_tier) {
    switch (max_tier) {
        case MW_BLUR_TIER_SCALAR: return MW_TIER_SCALAR;
        case MW_BLUR_TIER_BASE:   return MW_TIER_BASE;
        case MW_BLUR_TIER_AVX2:   return MW_TIER_AVX2;
        default:                  return MW_TIER_NONE;
    }
}

static uint32_t public_tier(mw_dispatch_tier tier) {
    switch (tier) {
        case MW_TIER_AVX512: return MW_BLUR_TIER_AVX512;
        case MW_TIER_AVX2:   return MW_BLUR_TIER_AVX2;
        case MW_TIER_BASE:   return MW_BLUR_TIER_BASE;
        default:             return MW_BLUR_TIER_SCALAR;
    }
}

/* Every kernel of a tier needs the same CPU features, so one stands for all. */
uint32_t mw_blur_hw_tier(void) {
    return public_tier(mw_blur_pack_select_h_mid_rgba_f32(MW_TIER_NONE));
}

uint32_t mw_blur_active_tier(void) {
    return public_tier(mw_blur_pack_select_h_mid_rgba_f32(mw_blur_pack_tier_cap()));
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

/* --- Best CPU tier, and explicit tiers limited to what the CPU supports --- */

void mw_blur_h_mid_rgba_f32(float *dst, size_t dst_len, const float *src, size_t src_len, const float *weights,
                            size_t weights_len, uint64_t mid_lo, uint64_t mid_hi, uint64_t radius) {
    mw_blur_pack_cpu_h_mid_rgba_f32(dst, dst_len, src, src_len, weights, weights_len, mid_lo, mid_hi, radius);
}
void mw_blur_h_mid_rgba_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len, const float *weights,
                                 size_t weights_len, uint64_t mid_lo, uint64_t mid_hi, uint64_t radius,
                                 uint32_t max_tier) {
    mw_blur_pack_capped_h_mid_rgba_f32(dst, dst_len, src, src_len, weights, weights_len, mid_lo, mid_hi, radius,
                                       cap_for(max_tier));
}

void mw_blur_h_mid_rgba_f32_fma(float *dst, size_t dst_len, const float *src, size_t src_len, const float *weights,
                                size_t weights_len, uint64_t mid_lo, uint64_t mid_hi, uint64_t radius) {
    mw_blur_pack_cpu_h_mid_rgba_f32_fma(dst, dst_len, src, src_len, weights, weights_len, mid_lo, mid_hi, radius);
}
void mw_blur_h_mid_rgba_f32_fma_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                     const float *weights, size_t weights_len, uint64_t mid_lo, uint64_t mid_hi,
                                     uint64_t radius, uint32_t max_tier) {
    mw_blur_pack_capped_h_mid_rgba_f32_fma(dst, dst_len, src, src_len, weights, weights_len, mid_lo, mid_hi, radius,
                                           cap_for(max_tier));
}

void mw_blur_v_mid_rgba_f32(float *dst, size_t dst_len, const float *src, size_t src_len, const float *weights,
                            size_t weights_len, uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi,
                            uint64_t radius) {
    mw_blur_pack_cpu_v_mid_rgba_f32(dst, dst_len, src, src_len, weights, weights_len, row_floats, y, x_lo, x_hi,
                                    radius);
}
void mw_blur_v_mid_rgba_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len, const float *weights,
                                 size_t weights_len, uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi,
                                 uint64_t radius, uint32_t max_tier) {
    mw_blur_pack_capped_v_mid_rgba_f32(dst, dst_len, src, src_len, weights, weights_len, row_floats, y, x_lo, x_hi,
                                       radius, cap_for(max_tier));
}

void mw_blur_v_mid_rgba_f32_fma(float *dst, size_t dst_len, const float *src, size_t src_len, const float *weights,
                                size_t weights_len, uint64_t row_floats, uint64_t y, uint64_t x_lo, uint64_t x_hi,
                                uint64_t radius) {
    mw_blur_pack_cpu_v_mid_rgba_f32_fma(dst, dst_len, src, src_len, weights, weights_len, row_floats, y, x_lo, x_hi,
                                        radius);
}
void mw_blur_v_mid_rgba_f32_fma_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                     const float *weights, size_t weights_len, uint64_t row_floats, uint64_t y,
                                     uint64_t x_lo, uint64_t x_hi, uint64_t radius, uint32_t max_tier) {
    mw_blur_pack_capped_v_mid_rgba_f32_fma(dst, dst_len, src, src_len, weights, weights_len, row_floats, y, x_lo,
                                           x_hi, radius, cap_for(max_tier));
}

/* --- Whole-image GPU blur for callers that hold slices. 0 means nothing ran. --- */

int mw_blur_rgba_f32_gpu_checked(float *dst, size_t dst_len, const float *src, size_t src_len,
                                 const float *weights, size_t weights_len,
                                 uint32_t width, uint32_t height, uint32_t radius, uint32_t clamp) {
    uint64_t pixels = (uint64_t)width * height;
    if (pixels > dst_len / 4 || pixels > src_len / 4 || radius >= weights_len) return 0;
    return mw_blur_rgba_f32_gpu(dst, src, weights, width, height, radius, clamp);
}
