/*
 * pkg/bytes C API over the dispatcher that `mallow pack` generates.
 *
 * bytes_pack_dispatch.c detects the CPU and calls the kernels. This file only
 * translates the public tier numbers and supplies the portable C fallback.
 */
#include "../include/mallow_bytes.h"
#include "bytes_pack.h"

/* The `scalar` tier in pack.tiers. */
void mw_add_bytes_scalar(uint8_t *dst, size_t dst_len, const uint8_t *src, size_t src_len) {
    if (dst_len > src_len) return;
    for (size_t i = 0; i < dst_len; ++i) dst[i] = (uint8_t)(dst[i] + src[i]);
}

static mw_dispatch_tier cap_for(uint32_t max_tier) {
    switch (max_tier) {
        case MW_BYTES_TIER_SCALAR: return MW_TIER_SCALAR;
        case MW_BYTES_TIER_BASE:   return MW_TIER_BASE;
        case MW_BYTES_TIER_AVX2:   return MW_TIER_AVX2;
        default:                   return MW_TIER_NONE;
    }
}

static uint32_t public_tier(mw_dispatch_tier tier) {
    switch (tier) {
        case MW_TIER_AVX512: return MW_BYTES_TIER_AVX512;
        case MW_TIER_AVX2:   return MW_BYTES_TIER_AVX2;
        case MW_TIER_BASE:   return MW_BYTES_TIER_BASE;
        case MW_TIER_NEON:   return MW_BYTES_TIER_ARM64;
        default:             return MW_BYTES_TIER_SCALAR;
    }
}

uint32_t mw_bytes_hw_tier(void) {
    return public_tier(mw_bytes_pack_select_add_bytes(MW_TIER_NONE));
}

uint32_t mw_bytes_active_tier(void) {
    return public_tier(mw_bytes_pack_select_add_bytes(mw_bytes_pack_tier_cap()));
}

const char *mw_bytes_tier_name(uint32_t tier) {
    switch (tier) {
        case MW_BYTES_TIER_SCALAR: return "scalar";
        case MW_BYTES_TIER_BASE:   return "base";
        case MW_BYTES_TIER_AVX2:   return "avx2";
        case MW_BYTES_TIER_AVX512: return "avx512";
        case MW_BYTES_TIER_ARM64:  return "arm64";
        default:                   return "unknown";
    }
}

void mw_add_bytes_tier(uint8_t *dst, size_t dst_len, const uint8_t *src, size_t src_len, uint32_t max_tier) {
    mw_bytes_pack_capped_add_bytes(dst, dst_len, src, src_len, cap_for(max_tier));
}

void mw_add_bytes(uint8_t *dst, size_t dst_len, const uint8_t *src, size_t src_len) {
    mw_bytes_pack_auto_add_bytes(dst, dst_len, src, src_len);
}
