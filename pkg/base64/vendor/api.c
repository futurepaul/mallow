/*
 * pkg/base64 C API over the dispatcher that `mallow pack` generates.
 *
 * base64_pack_dispatch.c detects the CPU and calls the Lean-certified kernels.
 * This file translates public tier numbers and supplies the portable C fallback.
 */
#include "../include/mallow_base64.h"
#include "base64_pack.h"

static const char B64_ENC[65] =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

static uint8_t b64_dec_val(uint8_t c) {
    if (c >= 'A' && c <= 'Z') return (uint8_t)(c - 'A');
    if (c >= 'a' && c <= 'z') return (uint8_t)(c - 'a' + 26u);
    if (c >= '0' && c <= '9') return (uint8_t)(c - '0' + 52u);
    if (c == '+') return 62u;
    if (c == '/') return 63u;
    return 255u;
}

uint64_t mw_base64_encode_c_scalar(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len) {
    if (src_len == 0 || src_len > 4611686018427387900ULL) return 0;
    size_t out_len = ((src_len + 2u) / 3u) * 4u;
    if (out_len > dst_len) return 0;
    size_t i = 0, o = 0;
    while (i + 3u <= src_len) {
        uint32_t b0 = src[i], b1 = src[i + 1], b2 = src[i + 2];
        dst[o]     = B64_ENC[b0 >> 2];
        dst[o + 1] = B64_ENC[((b0 & 3u) << 4) | (b1 >> 4)];
        dst[o + 2] = B64_ENC[((b1 & 15u) << 2) | (b2 >> 6)];
        dst[o + 3] = B64_ENC[b2 & 63u];
        i += 3; o += 4;
    }
    size_t rem = src_len - i;
    if (rem == 1u) {
        uint32_t b0 = src[i];
        dst[o]     = B64_ENC[b0 >> 2];
        dst[o + 1] = B64_ENC[(b0 & 3u) << 4];
        dst[o + 2] = '=';
        dst[o + 3] = '=';
    } else if (rem == 2u) {
        uint32_t b0 = src[i], b1 = src[i + 1];
        dst[o]     = B64_ENC[b0 >> 2];
        dst[o + 1] = B64_ENC[((b0 & 3u) << 4) | (b1 >> 4)];
        dst[o + 2] = B64_ENC[(b1 & 15u) << 2];
        dst[o + 3] = '=';
    }
    return (uint64_t)out_len;
}

uint64_t mw_base64_decode_c_scalar(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len) {
    if (src_len == 0) return 0;
    if ((src_len & 3u) != 0) return MW_BASE64_ERR;
    size_t pad = 0;
    if (src[src_len - 1] == '=') {
        pad = 1;
        if (src[src_len - 2] == '=') pad = 2;
    }
    size_t out_len = (src_len >> 2) * 3u - pad;
    if (out_len > dst_len) return MW_BASE64_ERR;
    size_t full_end = pad ? (src_len - 4u) : src_len;
    size_t i = 0, o = 0;
    while (i < full_end) {
        uint8_t v0 = b64_dec_val(src[i]);
        uint8_t v1 = b64_dec_val(src[i + 1]);
        uint8_t v2 = b64_dec_val(src[i + 2]);
        uint8_t v3 = b64_dec_val(src[i + 3]);
        if ((v0 | v1 | v2 | v3) & 0xC0u) return MW_BASE64_ERR;
        dst[o]     = (uint8_t)((v0 << 2) | (v1 >> 4));
        dst[o + 1] = (uint8_t)(((v1 & 15u) << 4) | (v2 >> 2));
        dst[o + 2] = (uint8_t)(((v2 & 3u) << 6) | v3);
        i += 4; o += 3;
    }
    if (pad == 1u) {
        uint8_t v0 = b64_dec_val(src[i]);
        uint8_t v1 = b64_dec_val(src[i + 1]);
        uint8_t v2 = b64_dec_val(src[i + 2]);
        if (((v0 | v1 | v2) & 0xC0u) || (v2 & 3u)) return MW_BASE64_ERR;
        dst[o]     = (uint8_t)((v0 << 2) | (v1 >> 4));
        dst[o + 1] = (uint8_t)(((v1 & 15u) << 4) | (v2 >> 2));
    } else if (pad == 2u) {
        uint8_t v0 = b64_dec_val(src[i]);
        uint8_t v1 = b64_dec_val(src[i + 1]);
        if (((v0 | v1) & 0xC0u) || (v1 & 15u)) return MW_BASE64_ERR;
        dst[o]     = (uint8_t)((v0 << 2) | (v1 >> 4));
    }
    return (uint64_t)out_len;
}

static mw_dispatch_tier cap_for(uint32_t max_tier) {
    switch (max_tier) {
        case MW_BASE64_TIER_SCALAR: return MW_TIER_SCALAR;
        case MW_BASE64_TIER_BASE:   return MW_TIER_BASE;
        case MW_BASE64_TIER_AVX2:   return MW_TIER_AVX2;
        default:                    return MW_TIER_NONE;
    }
}

static uint32_t public_tier(mw_dispatch_tier tier) {
    switch (tier) {
        case MW_TIER_AVX512: return MW_BASE64_TIER_AVX512;
        case MW_TIER_AVX2:   return MW_BASE64_TIER_AVX2;
        case MW_TIER_BASE:   return MW_BASE64_TIER_BASE;
        case MW_TIER_NEON:   return MW_BASE64_TIER_ARM64;
        default:             return MW_BASE64_TIER_SCALAR;
    }
}

uint32_t mw_base64_hw_tier(void) {
    return public_tier(mw_base64_pack_select_base64_encode(MW_TIER_NONE));
}

uint32_t mw_base64_active_tier(void) {
    return public_tier(mw_base64_pack_select_base64_encode(mw_base64_pack_tier_cap()));
}

const char *mw_base64_tier_name(uint32_t tier) {
    switch (tier) {
        case MW_BASE64_TIER_SCALAR: return "scalar";
        case MW_BASE64_TIER_BASE:   return "base";
        case MW_BASE64_TIER_AVX2:   return "avx2";
        case MW_BASE64_TIER_AVX512: return "avx512";
        case MW_BASE64_TIER_ARM64:  return "arm64";
        default:                    return "unknown";
    }
}

uint64_t mw_base64_encode_tier(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len, uint32_t max_tier) {
    return mw_base64_pack_capped_base64_encode(src, src_len, dst, dst_len, cap_for(max_tier));
}

uint64_t mw_base64_encode(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len) {
    return mw_base64_pack_auto_base64_encode(src, src_len, dst, dst_len);
}

uint64_t mw_base64_decode_tier(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len, uint32_t max_tier) {
    return mw_base64_pack_capped_base64_decode(src, src_len, dst, dst_len, cap_for(max_tier));
}

uint64_t mw_base64_decode(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len) {
    return mw_base64_pack_auto_base64_decode(src, src_len, dst, dst_len);
}
