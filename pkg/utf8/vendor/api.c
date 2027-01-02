/*
 * pkg/utf8 C API over the dispatcher that `mallow pack` generates.
 *
 * utf8_pack_dispatch.c detects the CPU and calls the Lean-certified kernels.
 * On AArch64, this wrapper supplies a 16-byte stack scratch buffer to the
 * Lean-certified NEON Keiser/Lemire kernel (`mw_utf8_validate_*_neon`).
 */
#include "../include/mallow_utf8.h"
#include "utf8_pack.h"

/* Portable C fallback (`scalar` tier in pack.tiers). */
uint64_t mw_utf8_validate_with_errors_c_scalar(const uint8_t *src, size_t len) {
    size_t pos = 0;
    while (pos < len) {
        uint8_t b0 = src[pos];
        if (b0 < 0x80u) {
            pos += 1;
            continue;
        }
        if (b0 < 0xC2u) {
            return (uint64_t)pos;
        }
        if (b0 < 0xE0u) {
            if (len - pos >= 2 && (src[pos + 1] & 0xC0u) == 0x80u) {
                pos += 2;
                continue;
            }
            return (uint64_t)pos;
        }
        if (b0 < 0xF0u) {
            if (len - pos >= 3) {
                uint8_t b1 = src[pos + 1];
                uint8_t b2 = src[pos + 2];
                if ((b1 & 0xC0u) == 0x80u && (b2 & 0xC0u) == 0x80u) {
                    if ((b0 == 0xE0u && b1 < 0xA0u) || (b0 == 0xEDu && b1 >= 0xA0u)) {
                        return (uint64_t)pos;
                    }
                    pos += 3;
                    continue;
                }
            }
            return (uint64_t)pos;
        }
        if (b0 <= 0xF4u) {
            if (len - pos >= 4) {
                uint8_t b1 = src[pos + 1];
                uint8_t b2 = src[pos + 2];
                uint8_t b3 = src[pos + 3];
                if ((b1 & 0xC0u) == 0x80u && (b2 & 0xC0u) == 0x80u && (b3 & 0xC0u) == 0x80u) {
                    if ((b0 == 0xF0u && b1 < 0x90u) || (b0 == 0xF4u && b1 >= 0x90u)) {
                        return (uint64_t)pos;
                    }
                    pos += 4;
                    continue;
                }
            }
            return (uint64_t)pos;
        }
        return (uint64_t)pos;
    }
    return (uint64_t)len;
}

uint64_t mw_utf8_validate_c_scalar(const uint8_t *src, size_t len) {
    return mw_utf8_validate_with_errors_c_scalar(src, len) == (uint64_t)len ? 1u : 0u;
}

static mw_dispatch_tier cap_for(uint32_t max_tier) {
    switch (max_tier) {
        case MW_UTF8_TIER_SCALAR: return MW_TIER_SCALAR;
        case MW_UTF8_TIER_BASE:   return MW_TIER_BASE;
        case MW_UTF8_TIER_AVX2:   return MW_TIER_AVX2;
        default:                  return MW_TIER_NONE;
    }
}

static uint32_t public_tier(mw_dispatch_tier tier) {
    switch (tier) {
        case MW_TIER_AVX512: return MW_UTF8_TIER_AVX512;
        case MW_TIER_AVX2:   return MW_UTF8_TIER_AVX2;
        case MW_TIER_BASE:   return MW_UTF8_TIER_BASE;
        case MW_TIER_NEON:   return MW_UTF8_TIER_ARM64;
        default:             return MW_UTF8_TIER_SCALAR;
    }
}

uint32_t mw_utf8_hw_tier(void) {
    return public_tier(mw_utf8_pack_select_utf8_validate(MW_TIER_NONE));
}

uint32_t mw_utf8_active_tier(void) {
    return public_tier(mw_utf8_pack_select_utf8_validate(mw_utf8_pack_tier_cap()));
}

const char *mw_utf8_tier_name(uint32_t tier) {
    switch (tier) {
        case MW_UTF8_TIER_SCALAR: return "scalar";
        case MW_UTF8_TIER_BASE:   return "base";
        case MW_UTF8_TIER_AVX2:   return "avx2";
        case MW_UTF8_TIER_AVX512: return "avx512";
        case MW_UTF8_TIER_ARM64:  return "arm64";
        default:                  return "unknown";
    }
}

uint64_t mw_utf8_validate_tier(const uint8_t *src, size_t len, uint32_t max_tier) {
#if defined(__aarch64__) || defined(_M_ARM64)
    if (max_tier >= MW_UTF8_TIER_ARM64) {
        uint8_t scratch[16];
        return mw_utf8_validate_neon(src, len, scratch, sizeof(scratch));
    }
#endif
    return mw_utf8_pack_capped_utf8_validate(src, len, cap_for(max_tier));
}

uint64_t mw_utf8_validate(const uint8_t *src, size_t len) {
#if defined(__aarch64__) || defined(_M_ARM64)
    if (mw_utf8_pack_select_utf8_validate(mw_utf8_pack_tier_cap()) == MW_TIER_NEON) {
        uint8_t scratch[16];
        return mw_utf8_validate_neon(src, len, scratch, sizeof(scratch));
    }
#endif
    return mw_utf8_pack_auto_utf8_validate(src, len);
}

uint64_t mw_utf8_validate_with_errors_tier(const uint8_t *src, size_t len, uint32_t max_tier) {
#if defined(__aarch64__) || defined(_M_ARM64)
    if (max_tier >= MW_UTF8_TIER_ARM64) {
        uint8_t scratch[16];
        return mw_utf8_validate_with_errors_neon(src, len, scratch, sizeof(scratch));
    }
#endif
    return mw_utf8_pack_capped_utf8_validate_with_errors(src, len, cap_for(max_tier));
}

uint64_t mw_utf8_validate_with_errors(const uint8_t *src, size_t len) {
#if defined(__aarch64__) || defined(_M_ARM64)
    if (mw_utf8_pack_select_utf8_validate_with_errors(mw_utf8_pack_tier_cap()) == MW_TIER_NEON) {
        uint8_t scratch[16];
        return mw_utf8_validate_with_errors_neon(src, len, scratch, sizeof(scratch));
    }
#endif
    return mw_utf8_pack_auto_utf8_validate_with_errors(src, len);
}
