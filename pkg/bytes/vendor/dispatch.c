/*
 * Mallow pkg/bytes runtime CPUID + XGETBV(0) dispatcher (zero-SIGILL graceful degradation).
 *
 * Tier hierarchy:
 *   x86_64:  AVX-512 (F+BW+BMI2+OS ZMM) -> AVX2 (AVX2+OS YMM) -> Baseline x86-64
 *   aarch64: ARM64 verified kernel
 *   other:   Portable C11 scalar fallback
 *
 * Override via environment variable: MALLOW_CPU_TIER=scalar|base|avx2|avx512|auto
 * Any requested tier is safely clamped to hardware capabilities (never SIGILLs).
 */
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "../include/mallow_bytes.h"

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
        return MW_BYTES_TIER_BASE;
    }

    mw_cpuid(1, 0, &eax, &ebx, &ecx, &edx);
    int has_osxsave = (ecx & (1u << 27)) != 0;
    int has_avx = (ecx & (1u << 28)) != 0;
    if (!has_osxsave || !has_avx || max_leaf < 7) {
        return MW_BYTES_TIER_BASE;
    }

    uint64_t xcr0 = mw_xgetbv0();
    int os_ymm = (xcr0 & 0x06u) == 0x06u;
    int os_zmm = (xcr0 & 0xE6u) == 0xE6u;
    if (!os_ymm) {
        return MW_BYTES_TIER_BASE;
    }

    mw_cpuid(7, 0, &eax, &ebx, &ecx, &edx);
    int has_avx2 = (ebx & (1u << 5)) != 0;
    int has_bmi2 = (ebx & (1u << 8)) != 0;
    int has_avx512f = (ebx & (1u << 16)) != 0;
    int has_avx512bw = (ebx & (1u << 30)) != 0;

    if (os_zmm && has_avx512f && has_avx512bw && has_bmi2) {
        return MW_BYTES_TIER_AVX512;
    }
    if (has_avx2) {
        return MW_BYTES_TIER_AVX2;
    }
    return MW_BYTES_TIER_BASE;
}

#elif defined(__aarch64__) || defined(_M_ARM64)

static uint32_t detect_hw_tier(void) {
    return MW_BYTES_TIER_ARM64;
}

#else

static uint32_t detect_hw_tier(void) {
    return MW_BYTES_TIER_SCALAR;
}

#endif

static void add_bytes_c_scalar(uint8_t *dst, size_t dst_len, const uint8_t *src, size_t src_len) {
    if (dst_len > src_len) {
        return;
    }
    for (size_t i = 0; i < dst_len; ++i) {
        dst[i] = (uint8_t)(dst[i] + src[i]);
    }
}

static atomic_uint g_cached_hw_tier = 0;
static atomic_uint g_cached_active_tier = 0;

uint32_t mw_bytes_hw_tier(void) {
    unsigned int cached = atomic_load_explicit(&g_cached_hw_tier, memory_order_relaxed);
    if (cached != 0) {
        return (uint32_t)(cached - 1u);
    }
    uint32_t hw = detect_hw_tier();
    atomic_store_explicit(&g_cached_hw_tier, hw + 1u, memory_order_relaxed);
    return hw;
}

static uint32_t clamp_tier(uint32_t req, uint32_t hw) {
#if defined(__x86_64__) || defined(_M_X64)
    if (req == MW_BYTES_TIER_SCALAR) {
        return MW_BYTES_TIER_SCALAR;
    }
    if (req == MW_BYTES_TIER_ARM64) {
        return hw;
    }
    return req < hw ? req : hw;
#elif defined(__aarch64__) || defined(_M_ARM64)
    if (req == MW_BYTES_TIER_SCALAR) {
        return MW_BYTES_TIER_SCALAR;
    }
    return MW_BYTES_TIER_ARM64;
#else
    (void)req;
    (void)hw;
    return MW_BYTES_TIER_SCALAR;
#endif
}

static uint32_t resolve_active_tier(void) {
    uint32_t hw = mw_bytes_hw_tier();
    const char *env = getenv("MALLOW_CPU_TIER");
    if (!env || env[0] == '\0' || strcmp(env, "auto") == 0) {
        return hw;
    }
    if (strcmp(env, "scalar") == 0) {
        return MW_BYTES_TIER_SCALAR;
    }
    if (strcmp(env, "base") == 0) {
        return clamp_tier(MW_BYTES_TIER_BASE, hw);
    }
    if (strcmp(env, "avx2") == 0) {
        return clamp_tier(MW_BYTES_TIER_AVX2, hw);
    }
    if (strcmp(env, "avx512") == 0) {
        return clamp_tier(MW_BYTES_TIER_AVX512, hw);
    }
    if (strcmp(env, "arm64") == 0) {
        return clamp_tier(MW_BYTES_TIER_ARM64, hw);
    }
    return hw;
}

uint32_t mw_bytes_active_tier(void) {
    unsigned int cached = atomic_load_explicit(&g_cached_active_tier, memory_order_relaxed);
    if (cached != 0) {
        return (uint32_t)(cached - 1u);
    }
    uint32_t active = resolve_active_tier();
    atomic_store_explicit(&g_cached_active_tier, active + 1u, memory_order_relaxed);
    return active;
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
    uint32_t tier = clamp_tier(max_tier, mw_bytes_hw_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (tier) {
        case MW_BYTES_TIER_AVX512:
            mw_add_bytes_avx512(dst, dst_len, src, src_len);
            return;
        case MW_BYTES_TIER_AVX2:
            mw_add_bytes_avx2(dst, dst_len, src, src_len);
            return;
        case MW_BYTES_TIER_BASE:
            mw_add_bytes_base(dst, dst_len, src, src_len);
            return;
        default:
            add_bytes_c_scalar(dst, dst_len, src, src_len);
            return;
    }
#elif defined(__aarch64__) || defined(_M_ARM64)
    if (tier == MW_BYTES_TIER_ARM64) {
        mw_add_bytes_arm64(dst, dst_len, src, src_len);
        return;
    }
    add_bytes_c_scalar(dst, dst_len, src, src_len);
#else
    (void)tier;
    add_bytes_c_scalar(dst, dst_len, src, src_len);
#endif
}

void mw_add_bytes(uint8_t *dst, size_t dst_len, const uint8_t *src, size_t src_len) {
    mw_add_bytes_tier(dst, dst_len, src, src_len, mw_bytes_active_tier());
}
