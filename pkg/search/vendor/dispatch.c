/*
 * Mallow pkg/search baseline-compiled runtime CPUID + XGETBV(0) + optional GPU dispatcher.
 *
 * Zero-SIGILL hardware hierarchy:
 *   GPU (NVIDIA PTX via lazy dlopen) -> AVX-512 (F+BW+BMI2+BMI1+POPCNT+OS ZMM)
 *   -> AVX2 (AVX2+BMI2+BMI1+POPCNT+OS YMM) -> Baseline x86-64 SWAR
 *   -> ARM64 SWAR -> Portable C11 scalar fallback.
 *
 * Controls:
 *   MALLOW_CPU_TIER=scalar|base|avx2|avx512|auto
 *   MALLOW_GPU=0|1
 *   MALLOW_GPU_MIN_BYTES=<bytes> (default: 16777216 = 16 MiB for Auto dispatch)
 */
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "../include/mallow_search.h"

#define MW_DEFAULT_GPU_MIN_BYTES (16ull * 1024ull * 1024ull)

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
    *eax = a; *ebx = b; *ecx = c; *edx = d;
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

static uint32_t detect_hw_cpu_tier(void) {
    uint32_t eax = 0, ebx = 0, ecx = 0, edx = 0;
    mw_cpuid(0, 0, &eax, &ebx, &ecx, &edx);
    uint32_t max_leaf = eax;
    if (max_leaf < 1) {
        return MW_SEARCH_TIER_BASE;
    }

    mw_cpuid(1, 0, &eax, &ebx, &ecx, &edx);
    int has_popcnt  = (ecx & (1u << 23)) != 0;
    int has_osxsave = (ecx & (1u << 27)) != 0;
    int has_avx     = (ecx & (1u << 28)) != 0;
    if (!has_popcnt || !has_osxsave || !has_avx || max_leaf < 7) {
        return MW_SEARCH_TIER_BASE;
    }

    uint64_t xcr0 = mw_xgetbv0();
    int os_ymm = (xcr0 & 0x06u) == 0x06u;
    int os_zmm = (xcr0 & 0xE6u) == 0xE6u;
    if (!os_ymm) {
        return MW_SEARCH_TIER_BASE;
    }

    mw_cpuid(7, 0, &eax, &ebx, &ecx, &edx);
    int has_bmi1     = (ebx & (1u << 3)) != 0;
    int has_avx2     = (ebx & (1u << 5)) != 0;
    int has_bmi2     = (ebx & (1u << 8)) != 0;
    int has_avx512f  = (ebx & (1u << 16)) != 0;
    int has_avx512bw = (ebx & (1u << 30)) != 0;

    if (!has_bmi1 || !has_bmi2 || !has_avx2) {
        return MW_SEARCH_TIER_BASE;
    }
    if (os_zmm && has_avx512f && has_avx512bw) {
        return MW_SEARCH_TIER_AVX512;
    }
    return MW_SEARCH_TIER_AVX2;
}

#elif defined(__aarch64__) || defined(_M_ARM64)

static uint32_t detect_hw_cpu_tier(void) {
    return MW_SEARCH_TIER_ARM64;
}

#else

static uint32_t detect_hw_cpu_tier(void) {
    return MW_SEARCH_TIER_SCALAR;
}

#endif

/* --- Portable C11 Scalar Fallbacks --- */

static uint64_t c_memchr_u8(const uint8_t *hay, size_t n, uint8_t needle) {
    for (size_t i = 0; i < n; ++i) {
        if (hay[i] == needle) return (uint64_t)i;
    }
    return (uint64_t)n;
}

static uint64_t c_count_byte_u8(const uint8_t *hay, size_t n, uint8_t needle) {
    uint64_t c = 0;
    for (size_t i = 0; i < n; ++i) {
        if (hay[i] == needle) ++c;
    }
    return c;
}

static uint64_t c_find_literal_u8(const uint8_t *hay, size_t hn, const uint8_t *ned, size_t nn) {
    if (nn == 0) return 0;
    if (nn > hn) return (uint64_t)hn;
    uint8_t first = ned[0];
    size_t last_off = nn - 1;
    uint8_t last = ned[last_off];
    size_t limit = hn - last_off;
    for (size_t i = 0; i < limit; ++i) {
        if (hay[i] == first && hay[i + last_off] == last) {
            size_t k = 1;
            while (k < last_off && hay[i + k] == ned[k]) ++k;
            if (k >= last_off) return (uint64_t)i;
        }
    }
    return (uint64_t)hn;
}

static uint64_t c_count_matching_lines_u8(const uint8_t *hay, size_t hn, const uint8_t *ned, size_t nn) {
    if (hn == 0) return 0;
    if (nn == 0) {
        uint64_t c = c_count_byte_u8(hay, hn, '\n');
        if (hay[hn - 1] != '\n') ++c;
        return c;
    }
    if (nn > hn) return 0;
    uint64_t count = 0;
    size_t cur = 0;
    while (cur < hn) {
        uint64_t rel = c_find_literal_u8(hay + cur, hn - cur, ned, nn);
        if (rel >= hn - cur) break;
        ++count;
        size_t nl = cur + (size_t)rel;
        while (nl < hn && hay[nl] != '\n') ++nl;
        if (nl >= hn) break;
        cur = nl + 1;
    }
    return count;
}

static atomic_uint g_hw_cpu_tier = 0;
static atomic_uint g_cpu_tier = 0;
static atomic_size_t g_gpu_min_bytes = 0;

uint32_t mw_search_hw_cpu_tier(void) {
    unsigned int c = atomic_load_explicit(&g_hw_cpu_tier, memory_order_relaxed);
    if (c != 0) return (uint32_t)(c - 1u);
    uint32_t hw = detect_hw_cpu_tier();
    atomic_store_explicit(&g_hw_cpu_tier, hw + 1u, memory_order_relaxed);
    return hw;
}

static uint32_t clamp_cpu_tier(uint32_t req, uint32_t hw) {
#if defined(__x86_64__) || defined(_M_X64)
    if (req == MW_SEARCH_TIER_SCALAR) return MW_SEARCH_TIER_SCALAR;
    if (req >= MW_SEARCH_TIER_ARM64) return hw;
    return req < hw ? req : hw;
#elif defined(__aarch64__) || defined(_M_ARM64)
    if (req == MW_SEARCH_TIER_SCALAR) return MW_SEARCH_TIER_SCALAR;
    return MW_SEARCH_TIER_ARM64;
#else
    (void)req; (void)hw;
    return MW_SEARCH_TIER_SCALAR;
#endif
}

uint32_t mw_search_cpu_tier(void) {
    unsigned int c = atomic_load_explicit(&g_cpu_tier, memory_order_relaxed);
    if (c != 0) return (uint32_t)(c - 1u);
    uint32_t hw = mw_search_hw_cpu_tier();
    uint32_t res = hw;
    const char *env = getenv("MALLOW_CPU_TIER");
    if (env && env[0] != '\0' && strcmp(env, "auto") != 0) {
        if (strcmp(env, "scalar") == 0) res = MW_SEARCH_TIER_SCALAR;
        else if (strcmp(env, "base") == 0) res = clamp_cpu_tier(MW_SEARCH_TIER_BASE, hw);
        else if (strcmp(env, "avx2") == 0) res = clamp_cpu_tier(MW_SEARCH_TIER_AVX2, hw);
        else if (strcmp(env, "avx512") == 0) res = clamp_cpu_tier(MW_SEARCH_TIER_AVX512, hw);
        else if (strcmp(env, "arm64") == 0) res = clamp_cpu_tier(MW_SEARCH_TIER_ARM64, hw);
    }
    atomic_store_explicit(&g_cpu_tier, res + 1u, memory_order_relaxed);
    return res;
}

static size_t auto_gpu_min_bytes(void) {
    size_t c = atomic_load_explicit(&g_gpu_min_bytes, memory_order_relaxed);
    if (c != 0) return c - 1u;
    size_t val = MW_DEFAULT_GPU_MIN_BYTES;
    const char *env = getenv("MALLOW_GPU_MIN_BYTES");
    if (env && env[0] != '\0') {
        char *end = NULL;
        unsigned long long parsed = strtoull(env, &end, 10);
        if (end != env) {
            val = (size_t)parsed;
        }
    }
    atomic_store_explicit(&g_gpu_min_bytes, val + 1u, memory_order_relaxed);
    return val;
}

uint32_t mw_search_active_tier(void) {
    return mw_search_cpu_tier();
}

const char *mw_search_tier_name(uint32_t tier) {
    switch (tier) {
        case MW_SEARCH_TIER_SCALAR: return "scalar";
        case MW_SEARCH_TIER_BASE:   return "base";
        case MW_SEARCH_TIER_AVX2:   return "avx2";
        case MW_SEARCH_TIER_AVX512: return "avx512";
        case MW_SEARCH_TIER_ARM64:  return "arm64";
        case MW_SEARCH_TIER_GPU:    return "gpu";
        default:                    return "unknown";
    }
}

/* --- Explicit Safe CPU Tier Entrypoints --- */

uint64_t mw_memchr_u8_tier(const uint8_t *hay, size_t len, uint8_t needle, uint32_t max_tier) {
    uint32_t t = clamp_cpu_tier(max_tier, mw_search_hw_cpu_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (t) {
        case MW_SEARCH_TIER_AVX512: return mw_memchr_u8_avx512(hay, len, needle);
        case MW_SEARCH_TIER_AVX2:   return mw_memchr_u8_avx2(hay, len, needle);
        case MW_SEARCH_TIER_BASE:   return mw_memchr_u8_base(hay, len, needle);
        default:                    return c_memchr_u8(hay, len, needle);
    }
#elif defined(__aarch64__) || defined(_M_ARM64)
    return t == MW_SEARCH_TIER_ARM64 ? mw_memchr_u8_arm64(hay, len, needle) : c_memchr_u8(hay, len, needle);
#else
    (void)t;
    return c_memchr_u8(hay, len, needle);
#endif
}

uint64_t mw_count_byte_u8_tier(const uint8_t *hay, size_t len, uint8_t needle, uint32_t max_tier) {
    uint32_t t = clamp_cpu_tier(max_tier, mw_search_hw_cpu_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (t) {
        case MW_SEARCH_TIER_AVX512: return mw_count_byte_u8_avx512(hay, len, needle);
        case MW_SEARCH_TIER_AVX2:   return mw_count_byte_u8_avx2(hay, len, needle);
        case MW_SEARCH_TIER_BASE:   return mw_count_byte_u8_base(hay, len, needle);
        default:                    return c_count_byte_u8(hay, len, needle);
    }
#elif defined(__aarch64__) || defined(_M_ARM64)
    return t == MW_SEARCH_TIER_ARM64 ? mw_count_byte_u8_arm64(hay, len, needle) : c_count_byte_u8(hay, len, needle);
#else
    (void)t;
    return c_count_byte_u8(hay, len, needle);
#endif
}

uint64_t mw_find_literal_u8_tier(const uint8_t *hay, size_t hlen,
                                 const uint8_t *ned, size_t nlen, uint32_t max_tier) {
    uint32_t t = clamp_cpu_tier(max_tier, mw_search_hw_cpu_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (t) {
        case MW_SEARCH_TIER_AVX512: return mw_find_literal_u8_avx512(hay, hlen, ned, nlen);
        case MW_SEARCH_TIER_AVX2:   return mw_find_literal_u8_avx2(hay, hlen, ned, nlen);
        case MW_SEARCH_TIER_BASE:   return mw_find_literal_u8_base(hay, hlen, ned, nlen);
        default:                    return c_find_literal_u8(hay, hlen, ned, nlen);
    }
#elif defined(__aarch64__) || defined(_M_ARM64)
    return t == MW_SEARCH_TIER_ARM64 ? mw_find_literal_u8_arm64(hay, hlen, ned, nlen) : c_find_literal_u8(hay, hlen, ned, nlen);
#else
    (void)t;
    return c_find_literal_u8(hay, hlen, ned, nlen);
#endif
}

uint64_t mw_count_matching_lines_u8_tier(const uint8_t *hay, size_t hlen,
                                         const uint8_t *ned, size_t nlen, uint32_t max_tier) {
    uint32_t t = clamp_cpu_tier(max_tier, mw_search_hw_cpu_tier());
#if defined(__x86_64__) || defined(_M_X64)
    switch (t) {
        case MW_SEARCH_TIER_AVX512: return mw_count_matching_lines_u8_avx512(hay, hlen, ned, nlen);
        case MW_SEARCH_TIER_AVX2:   return mw_count_matching_lines_u8_avx2(hay, hlen, ned, nlen);
        case MW_SEARCH_TIER_BASE:   return mw_count_matching_lines_u8_base(hay, hlen, ned, nlen);
        default:                    return c_count_matching_lines_u8(hay, hlen, ned, nlen);
    }
#elif defined(__aarch64__) || defined(_M_ARM64)
    return t == MW_SEARCH_TIER_ARM64 ? mw_count_matching_lines_u8_arm64(hay, hlen, ned, nlen)
                                     : c_count_matching_lines_u8(hay, hlen, ned, nlen);
#else
    (void)t;
    return c_count_matching_lines_u8(hay, hlen, ned, nlen);
#endif
}

/* --- CPU-Only Dispatched Entrypoints --- */

uint64_t mw_memchr_u8_cpu(const uint8_t *hay, size_t len, uint8_t needle) {
    return mw_memchr_u8_tier(hay, len, needle, mw_search_cpu_tier());
}
uint64_t mw_count_byte_u8_cpu(const uint8_t *hay, size_t len, uint8_t needle) {
    return mw_count_byte_u8_tier(hay, len, needle, mw_search_cpu_tier());
}
uint64_t mw_find_literal_u8_cpu(const uint8_t *hay, size_t hlen, const uint8_t *ned, size_t nlen) {
    return mw_find_literal_u8_tier(hay, hlen, ned, nlen, mw_search_cpu_tier());
}
uint64_t mw_count_matching_lines_u8_cpu(const uint8_t *hay, size_t hlen, const uint8_t *ned, size_t nlen) {
    return mw_count_matching_lines_u8_tier(hay, hlen, ned, nlen, mw_search_cpu_tier());
}

/* --- GPU-Preferred Entrypoints (silently fall back to CPU if GPU unavailable) --- */

uint64_t mw_memchr_u8_gpu(const uint8_t *hay, size_t len, uint8_t needle) {
    uint64_t res = 0;
    if (mw_gpu_try_memchr(hay, len, needle, &res)) return res;
    return mw_memchr_u8_cpu(hay, len, needle);
}
uint64_t mw_count_byte_u8_gpu(const uint8_t *hay, size_t len, uint8_t needle) {
    uint64_t res = 0;
    if (mw_gpu_try_count_byte(hay, len, needle, &res)) return res;
    return mw_count_byte_u8_cpu(hay, len, needle);
}
uint64_t mw_find_literal_u8_gpu(const uint8_t *hay, size_t hlen, const uint8_t *ned, size_t nlen) {
    uint64_t res = 0;
    if (mw_gpu_try_find_literal(hay, hlen, ned, nlen, &res)) return res;
    return mw_find_literal_u8_cpu(hay, hlen, ned, nlen);
}
uint64_t mw_count_matching_lines_u8_gpu(const uint8_t *hay, size_t hlen, const uint8_t *ned, size_t nlen) {
    uint64_t res = 0;
    if (mw_gpu_try_count_matching_lines(hay, hlen, ned, nlen, &res)) return res;
    return mw_count_matching_lines_u8_cpu(hay, hlen, ned, nlen);
}

/* --- Auto-Dispatched Entrypoints --- */

uint64_t mw_memchr_u8(const uint8_t *hay, size_t len, uint8_t needle) {
    if (len >= auto_gpu_min_bytes()) {
        uint64_t res = 0;
        if (mw_gpu_try_memchr(hay, len, needle, &res)) return res;
    }
    return mw_memchr_u8_cpu(hay, len, needle);
}
uint64_t mw_count_byte_u8(const uint8_t *hay, size_t len, uint8_t needle) {
    if (len >= auto_gpu_min_bytes()) {
        uint64_t res = 0;
        if (mw_gpu_try_count_byte(hay, len, needle, &res)) return res;
    }
    return mw_count_byte_u8_cpu(hay, len, needle);
}
uint64_t mw_find_literal_u8(const uint8_t *hay, size_t hlen, const uint8_t *ned, size_t nlen) {
    if (hlen >= auto_gpu_min_bytes()) {
        uint64_t res = 0;
        if (mw_gpu_try_find_literal(hay, hlen, ned, nlen, &res)) return res;
    }
    return mw_find_literal_u8_cpu(hay, hlen, ned, nlen);
}
uint64_t mw_count_matching_lines_u8(const uint8_t *hay, size_t hlen, const uint8_t *ned, size_t nlen) {
    if (hlen >= auto_gpu_min_bytes()) {
        uint64_t res = 0;
        if (mw_gpu_try_count_matching_lines(hay, hlen, ned, nlen, &res)) return res;
    }
    return mw_count_matching_lines_u8_cpu(hay, hlen, ned, nlen);
}
