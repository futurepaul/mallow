/*
 * pkg/search C API over the dispatcher that `mallow pack` generates.
 *
 * search_pack_dispatch.c detects the CPU, calls the kernels and refuses the GPU
 * for a haystack that is not 16-byte aligned. This file translates the public
 * tier numbers, applies the GPU size threshold and supplies the C fallbacks.
 *
 * Controls:
 *   MALLOW_CPU_TIER=scalar|base|avx2|avx512|auto
 *   MALLOW_GPU=0|1
 *   MALLOW_GPU_MIN_BYTES=<bytes> (default: 16777216 = 16 MiB for Auto dispatch)
 */
#include <stdatomic.h>
#include <stdlib.h>

#include "../include/mallow_search.h"
#include "search_pack.h"

#define MW_DEFAULT_GPU_MIN_BYTES (16ull * 1024ull * 1024ull)

/* --- The `scalar` tiers in pack.tiers --- */

uint64_t mw_memchr_u8_scalar(const uint8_t *hay, size_t n, uint8_t needle) {
    for (size_t i = 0; i < n; ++i) {
        if (hay[i] == needle) return (uint64_t)i;
    }
    return (uint64_t)n;
}

uint64_t mw_count_byte_u8_scalar(const uint8_t *hay, size_t n, uint8_t needle) {
    uint64_t c = 0;
    for (size_t i = 0; i < n; ++i) {
        if (hay[i] == needle) ++c;
    }
    return c;
}

uint64_t mw_find_literal_u8_scalar(const uint8_t *hay, size_t hn, const uint8_t *ned, size_t nn) {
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

uint64_t mw_count_matching_lines_u8_scalar(const uint8_t *hay, size_t hn, const uint8_t *ned, size_t nn) {
    if (hn == 0) return 0;
    if (nn == 0) {
        uint64_t c = mw_count_byte_u8_scalar(hay, hn, '\n');
        if (hay[hn - 1] != '\n') ++c;
        return c;
    }
    if (nn > hn) return 0;
    uint64_t count = 0;
    size_t cur = 0;
    while (cur < hn) {
        uint64_t rel = mw_find_literal_u8_scalar(hay + cur, hn - cur, ned, nn);
        if (rel >= hn - cur) break;
        ++count;
        size_t nl = cur + (size_t)rel;
        while (nl < hn && hay[nl] != '\n') ++nl;
        if (nl >= hn) break;
        cur = nl + 1;
    }
    return count;
}

/* --- Tier numbers --- */

static mw_dispatch_tier cap_for(uint32_t max_tier) {
    switch (max_tier) {
        case MW_SEARCH_TIER_SCALAR: return MW_TIER_SCALAR;
        case MW_SEARCH_TIER_BASE:   return MW_TIER_BASE;
        case MW_SEARCH_TIER_AVX2:   return MW_TIER_AVX2;
        default:                    return MW_TIER_NONE;
    }
}

static uint32_t public_tier(mw_dispatch_tier tier) {
    switch (tier) {
        case MW_TIER_AVX512: return MW_SEARCH_TIER_AVX512;
        case MW_TIER_AVX2:   return MW_SEARCH_TIER_AVX2;
        case MW_TIER_BASE:   return MW_SEARCH_TIER_BASE;
        case MW_TIER_NEON:   return MW_SEARCH_TIER_ARM64;
        default:             return MW_SEARCH_TIER_SCALAR;
    }
}

/* Line counting needs every CPU feature that any of the four kernels needs. */
uint32_t mw_search_hw_cpu_tier(void) {
    return public_tier(mw_search_pack_select_count_matching_lines_u8(MW_TIER_NONE));
}

uint32_t mw_search_cpu_tier(void) {
    return public_tier(mw_search_pack_select_count_matching_lines_u8(mw_search_pack_tier_cap()));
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

/* --- Explicit CPU tiers, limited to what the CPU supports --- */

uint64_t mw_memchr_u8_tier(const uint8_t *hay, size_t len, uint8_t needle, uint32_t max_tier) {
    return mw_search_pack_capped_memchr_u8(hay, len, needle, cap_for(max_tier));
}
uint64_t mw_count_byte_u8_tier(const uint8_t *hay, size_t len, uint8_t needle, uint32_t max_tier) {
    return mw_search_pack_capped_count_byte_u8(hay, len, needle, cap_for(max_tier));
}
uint64_t mw_find_literal_u8_tier(const uint8_t *hay, size_t hlen, const uint8_t *ned, size_t nlen, uint32_t max_tier) {
    return mw_search_pack_capped_find_literal_u8(hay, hlen, ned, nlen, cap_for(max_tier));
}
uint64_t mw_count_matching_lines_u8_tier(const uint8_t *hay, size_t hlen, const uint8_t *ned, size_t nlen, uint32_t max_tier) {
    return mw_search_pack_capped_count_matching_lines_u8(hay, hlen, ned, nlen, cap_for(max_tier));
}

/* --- Best CPU tier, never the GPU --- */

uint64_t mw_memchr_u8_cpu(const uint8_t *hay, size_t len, uint8_t needle) {
    return mw_search_pack_cpu_memchr_u8(hay, len, needle);
}
uint64_t mw_count_byte_u8_cpu(const uint8_t *hay, size_t len, uint8_t needle) {
    return mw_search_pack_cpu_count_byte_u8(hay, len, needle);
}
uint64_t mw_find_literal_u8_cpu(const uint8_t *hay, size_t hlen, const uint8_t *ned, size_t nlen) {
    return mw_search_pack_cpu_find_literal_u8(hay, hlen, ned, nlen);
}
uint64_t mw_count_matching_lines_u8_cpu(const uint8_t *hay, size_t hlen, const uint8_t *ned, size_t nlen) {
    return mw_search_pack_cpu_count_matching_lines_u8(hay, hlen, ned, nlen);
}

/* --- GPU at any size. The CPU takes over for a missing GPU or a misaligned haystack. --- */

static void register_gpu(void) {
    static atomic_bool done;
    if (atomic_load_explicit(&done, memory_order_acquire)) return;
    mw_search_pack_gpu_memchr_u8_register(mw_gpu_try_memchr);
    mw_search_pack_gpu_count_byte_u8_register(mw_gpu_try_count_byte);
    mw_search_pack_gpu_find_literal_u8_register(mw_gpu_try_find_literal);
    mw_search_pack_gpu_count_matching_lines_u8_register(mw_gpu_try_count_matching_lines);
    atomic_store_explicit(&done, true, memory_order_release);
}

uint64_t mw_memchr_u8_gpu(const uint8_t *hay, size_t len, uint8_t needle) {
    register_gpu();
    return mw_search_pack_auto_memchr_u8(hay, len, needle);
}
uint64_t mw_count_byte_u8_gpu(const uint8_t *hay, size_t len, uint8_t needle) {
    register_gpu();
    return mw_search_pack_auto_count_byte_u8(hay, len, needle);
}
uint64_t mw_find_literal_u8_gpu(const uint8_t *hay, size_t hlen, const uint8_t *ned, size_t nlen) {
    register_gpu();
    return mw_search_pack_auto_find_literal_u8(hay, hlen, ned, nlen);
}
uint64_t mw_count_matching_lines_u8_gpu(const uint8_t *hay, size_t hlen, const uint8_t *ned, size_t nlen) {
    register_gpu();
    return mw_search_pack_auto_count_matching_lines_u8(hay, hlen, ned, nlen);
}

/* --- GPU from MALLOW_GPU_MIN_BYTES up, else the best CPU tier --- */

/* pack.tiers sets no GPU minimum because the environment can change this one. */
static bool wants_gpu(size_t len) {
    static atomic_size_t cached; /* threshold + 1 */
    size_t min = atomic_load_explicit(&cached, memory_order_relaxed);
    if (min == 0) {
        min = MW_DEFAULT_GPU_MIN_BYTES;
        const char *env = getenv("MALLOW_GPU_MIN_BYTES");
        if (env && env[0] != '\0') {
            char *end = NULL;
            unsigned long long parsed = strtoull(env, &end, 10);
            if (end != env) min = (size_t)parsed;
        }
        if (min == SIZE_MAX) --min;
        atomic_store_explicit(&cached, ++min, memory_order_relaxed);
    }
    return len >= min - 1;
}

uint64_t mw_memchr_u8(const uint8_t *hay, size_t len, uint8_t needle) {
    return wants_gpu(len) ? mw_memchr_u8_gpu(hay, len, needle) : mw_memchr_u8_cpu(hay, len, needle);
}
uint64_t mw_count_byte_u8(const uint8_t *hay, size_t len, uint8_t needle) {
    return wants_gpu(len) ? mw_count_byte_u8_gpu(hay, len, needle) : mw_count_byte_u8_cpu(hay, len, needle);
}
uint64_t mw_find_literal_u8(const uint8_t *hay, size_t hlen, const uint8_t *ned, size_t nlen) {
    return wants_gpu(hlen) ? mw_find_literal_u8_gpu(hay, hlen, ned, nlen) : mw_find_literal_u8_cpu(hay, hlen, ned, nlen);
}
uint64_t mw_count_matching_lines_u8(const uint8_t *hay, size_t hlen, const uint8_t *ned, size_t nlen) {
    return wants_gpu(hlen) ? mw_count_matching_lines_u8_gpu(hay, hlen, ned, nlen)
                           : mw_count_matching_lines_u8_cpu(hay, hlen, ned, nlen);
}
