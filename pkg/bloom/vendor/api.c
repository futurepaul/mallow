/*
 * pkg/bloom C API over the dispatcher that `mallow pack` generates.
 *
 * bloom_pack_dispatch.c detects the CPU and calls the kernels. This file translates
 * the public tier numbers and supplies the C fallbacks and the GPU runners.
 *
 * MALLOW_CPU_TIER=scalar|base|avx2|avx512|auto can only lower the detected tier.
 */
#include <stdatomic.h>

#include "../include/mallow_bloom.h"
#include "bloom_pack.h"

/* --- The `scalar` tiers in pack.tiers --- */

void mw_bloom_psf_h_b8_row_f32_scalar(float *dst, size_t dst_len, const float *src, size_t src_len,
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

void mw_bloom_psf_v_b8_row_f32_scalar(float *dst, size_t dst_len, const float *src, size_t src_len,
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

void mw_bloom_psf_reduce_v_b9_row_f32_scalar(float *dst, size_t dst_len, const float *src, size_t src_len,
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

void mw_bloom_blend_lerp_rgba_f32_scalar(float *dst, size_t dst_len, const float *src, size_t src_len,
                                         float k_rgb, float k_a) {
    if (dst_len > src_len) return;
    for (size_t i = 0; i < dst_len; ++i) {
        float k = ((i & 3u) == 3u) ? k_a : k_rgb;
        dst[i] += (src[i] - dst[i]) * k;
    }
}

void mw_bloom_expand_tap13_row_f32_scalar(float *dst, size_t dst_len, const float *src, size_t src_len,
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

/* --- Tier numbers --- */

static mw_dispatch_tier cap_for(uint32_t max_tier) {
    switch (max_tier) {
        case MW_BLOOM_TIER_SCALAR: return MW_TIER_SCALAR;
        case MW_BLOOM_TIER_BASE:   return MW_TIER_BASE;
        case MW_BLOOM_TIER_AVX2:   return MW_TIER_AVX2;
        default:                   return MW_TIER_NONE;
    }
}

static uint32_t public_tier(mw_dispatch_tier tier) {
    switch (tier) {
        case MW_TIER_AVX512: return MW_BLOOM_TIER_AVX512;
        case MW_TIER_AVX2:   return MW_BLOOM_TIER_AVX2;
        case MW_TIER_BASE:   return MW_BLOOM_TIER_BASE;
        default:             return MW_BLOOM_TIER_SCALAR;
    }
}

/* Every kernel of a tier needs the same CPU features, so one stands for all. */
uint32_t mw_bloom_hw_tier(void) {
    return public_tier(mw_bloom_pack_select_psf_h_b8_row_f32(MW_TIER_NONE));
}

uint32_t mw_bloom_active_tier(void) {
    return public_tier(mw_bloom_pack_select_psf_h_b8_row_f32(mw_bloom_pack_tier_cap()));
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

/* --- Best CPU tier, and explicit tiers limited to what the CPU supports --- */

void mw_bloom_psf_h_b8_row_f32(float *dst, size_t dst_len, const float *src, size_t src_len, uint64_t px_lo,
                               uint64_t px_hi) {
    mw_bloom_pack_cpu_psf_h_b8_row_f32(dst, dst_len, src, src_len, px_lo, px_hi);
}
void mw_bloom_psf_h_b8_row_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len, uint64_t px_lo,
                                    uint64_t px_hi, uint32_t max_tier) {
    mw_bloom_pack_capped_psf_h_b8_row_f32(dst, dst_len, src, src_len, px_lo, px_hi, cap_for(max_tier));
}

void mw_bloom_psf_v_b8_row_f32(float *dst, size_t dst_len, const float *src, size_t src_len, uint64_t row_floats,
                               uint64_t y) {
    mw_bloom_pack_cpu_psf_v_b8_row_f32(dst, dst_len, src, src_len, row_floats, y);
}
void mw_bloom_psf_v_b8_row_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                    uint64_t row_floats, uint64_t y, uint32_t max_tier) {
    mw_bloom_pack_capped_psf_v_b8_row_f32(dst, dst_len, src, src_len, row_floats, y, cap_for(max_tier));
}

void mw_bloom_psf_reduce_v_b9_row_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                      uint64_t row_floats, uint64_t y_out) {
    mw_bloom_pack_cpu_psf_reduce_v_b9_row_f32(dst, dst_len, src, src_len, row_floats, y_out);
}
void mw_bloom_psf_reduce_v_b9_row_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                           uint64_t row_floats, uint64_t y_out, uint32_t max_tier) {
    mw_bloom_pack_capped_psf_reduce_v_b9_row_f32(dst, dst_len, src, src_len, row_floats, y_out, cap_for(max_tier));
}

void mw_bloom_blend_lerp_rgba_f32(float *dst, size_t dst_len, const float *src, size_t src_len, float k_rgb,
                                  float k_a) {
    mw_bloom_pack_cpu_blend_lerp_rgba_f32(dst, dst_len, src, src_len, k_rgb, k_a);
}
void mw_bloom_blend_lerp_rgba_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len, float k_rgb,
                                       float k_a, uint32_t max_tier) {
    mw_bloom_pack_capped_blend_lerp_rgba_f32(dst, dst_len, src, src_len, k_rgb, k_a, cap_for(max_tier));
}

void mw_bloom_expand_tap13_row_f32(float *dst, size_t dst_len, const float *src, size_t src_len,
                                   uint64_t row_floats, uint64_t y_out, float k_rgb, float k_a) {
    mw_bloom_pack_cpu_expand_tap13_row_f32(dst, dst_len, src, src_len, row_floats, y_out, k_rgb, k_a);
}
void mw_bloom_expand_tap13_row_f32_tier(float *dst, size_t dst_len, const float *src, size_t src_len,
                                        uint64_t row_floats, uint64_t y_out, float k_rgb, float k_a,
                                        uint32_t max_tier) {
    mw_bloom_pack_capped_expand_tap13_row_f32(dst, dst_len, src, src_len, row_floats, y_out, k_rgb, k_a,
                                              cap_for(max_tier));
}

/*
 * --- GPU when it can take the call, else the best CPU tier ---
 *
 * The dispatcher skips the runner when a buffer that its kernel reads 16 bytes at
 * a time is not 16-byte aligned. A runner that returns false has changed nothing.
 */

/* The kernels index with u32 and round up to whole workgroups. */
#define MW_GPU_MAX_FLOATS 0x3FFFFFFFu

/* The CPU kernels also blend a partial last pixel, which the GPU kernel has no code for. */
static bool gpu_blend_lerp(float *dst, size_t dst_len, const float *src, size_t src_len, float k_rgb, float k_a) {
    if (dst_len > src_len || dst_len % 4 != 0 || dst_len > MW_GPU_MAX_FLOATS) return false;
    return mw_bloom_blend_lerp_rgba_f32_gpu(dst, src, (uint32_t)(dst_len / 4), k_rgb, k_a);
}

static void register_gpu(void) {
    static atomic_bool done;
    if (atomic_load_explicit(&done, memory_order_acquire)) return;
    mw_bloom_pack_gpu_blend_lerp_rgba_f32_register(gpu_blend_lerp);
    atomic_store_explicit(&done, true, memory_order_release);
}

void mw_bloom_blend_lerp_rgba_f32_auto(float *dst, size_t dst_len, const float *src, size_t src_len, float k_rgb,
                                       float k_a) {
    register_gpu();
    mw_bloom_pack_auto_blend_lerp_rgba_f32(dst, dst_len, src, src_len, k_rgb, k_a);
}

/* --- Whole-image GPU PSF for callers that hold slices. 0 means nothing ran. --- */

int mw_bloom_psf_b8_rgba_f32_gpu_checked(float *dst, size_t dst_len, const float *src, size_t src_len,
                                         uint32_t width, uint32_t height) {
    uint64_t pixels = (uint64_t)width * height;
    if (pixels > dst_len / 4 || pixels > src_len / 4) return 0;
    return mw_bloom_psf_b8_rgba_f32_gpu(dst, src, width, height);
}
