/*
 * Runtime CPUID + XGETBV(0) dispatcher for Lean-certified Mallow bgrep kernels.
 *
 * Environment controls:
 *   MALLOW_BGREP=0           -> disable Mallow acceleration (use pure-Blood fallback)
 *   MALLOW_CPU_TIER=auto|avx512|avx2|base|scalar (clamped safely to hardware CPUID)
 */
#define _GNU_SOURCE
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#if defined(__linux__)
#include <sys/mman.h>
#ifndef MADV_POPULATE_READ
#define MADV_POPULATE_READ 22
#endif
#endif

#if defined(__x86_64__) || defined(_M_X64)
#include <cpuid.h>
#endif

/* Lean-certified Mallow kernels (bgrep_avx512.o, bgrep_avx2.o, bgrep_base.o) */
extern uint64_t bgrep_find_byte_avx512(const uint8_t *hay, size_t hay_len, uint8_t c);
extern uint64_t bgrep_count_m3_avx512(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen);
extern uint64_t bgrep_count_m4_avx512(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen);
extern uint64_t bgrep_count_m5_avx512(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen);
extern uint64_t bgrep_count_skip_u32_avx512(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen, uint64_t k1, uint64_t k2);
extern uint64_t bgrep_count_skip_u64_avx512(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen, uint64_t k1, uint64_t k2);
extern uint64_t bgrep_prefix_u64_avx512(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen, uint64_t *out_at, size_t out_len);
extern uint64_t bgrep_count_pair_gen_avx512(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen, uint64_t k1, uint64_t k2);

extern uint64_t bgrep_count_rare_avx2(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen, uint64_t rk);
extern uint64_t bgrep_count_pair_u32_avx2(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen, uint64_t k1, uint64_t k2);
extern uint64_t bgrep_count_pair_u64_avx2(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen, uint64_t k1, uint64_t k2);
extern uint64_t bgrep_count_pair_gen_avx2(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen, uint64_t k1, uint64_t k2);

extern uint64_t bgrep_count_lit_lines_base(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen, uint64_t k1, uint64_t k2);

/* Tier IDs: 0=blood-fallback/scalar, 1=base, 2=avx2, 3=avx512 */
static int g_cached_tier = -1;

static uint32_t detect_hw_tier(void) {
#if defined(__x86_64__) || defined(_M_X64)
    unsigned int eax = 0, ebx = 0, ecx = 0, edx = 0;
    if (!__get_cpuid(1, &eax, &ebx, &ecx, &edx)) return 1u;
    int has_osxsave = (ecx & (1u << 27)) != 0;
    int has_avx = (ecx & (1u << 28)) != 0;
    if (!has_osxsave || !has_avx) return 1u;
    uint32_t xcr0_lo = 0, xcr0_hi = 0;
    __asm__ __volatile__("xgetbv" : "=a"(xcr0_lo), "=d"(xcr0_hi) : "c"(0));
    if ((xcr0_lo & 0x6u) != 0x6u) return 1u;

    unsigned int max_leaf = __get_cpuid_max(0, NULL);
    if (max_leaf < 7) return 1u;
    __cpuid_count(7, 0, eax, ebx, ecx, edx);
    int has_avx2 = (ebx & (1u << 5)) != 0;
    int has_bmi2 = (ebx & (1u << 8)) != 0;
    if (!has_avx2 || !has_bmi2) return 1u;

    int has_avx512f = (ebx & (1u << 16)) != 0;
    int has_avx512bw = (ebx & (1u << 30)) != 0;
    int os_avx512 = (xcr0_lo & 0xE6u) == 0xE6u;
    if (has_avx512f && has_avx512bw && os_avx512) return 3u;
    return 2u;
#else
    return 0u;
#endif
}

uint32_t bgrep_mallow_active_tier(void) {
    int t = __atomic_load_n(&g_cached_tier, __ATOMIC_RELAXED);
    if (t >= 0) return (uint32_t)t;

    const char *en = getenv("MALLOW_BGREP");
    if (en && strcmp(en, "0") == 0) {
        __atomic_store_n(&g_cached_tier, 0, __ATOMIC_RELAXED);
        return 0u;
    }
    uint32_t hw = detect_hw_tier();
    uint32_t sel = hw;
    const char *req = getenv("MALLOW_CPU_TIER");
    if (req && req[0] != '\0' && strcmp(req, "auto") != 0) {
        if (strcmp(req, "scalar") == 0 || strcmp(req, "blood") == 0) {
            sel = 0u;
        } else if (strcmp(req, "base") == 0) {
            sel = hw >= 1u ? 1u : 0u;
        } else if (strcmp(req, "avx2") == 0) {
            sel = hw >= 2u ? 2u : hw;
        } else if (strcmp(req, "avx512") == 0) {
            sel = hw >= 3u ? 3u : hw;
        }
    }
    __atomic_store_n(&g_cached_tier, (int)sel, __ATOMIC_RELAXED);
    return sel;
}

static inline uint64_t bgrep_dispatch_dense_avx512(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2
) {
    if (hay_len < nlen) return 0u;
    if (nlen == 3) {
        return bgrep_count_m3_avx512(hay, hay_len, needle, nlen);
    }
    if (nlen == 4) {
        return bgrep_count_m4_avx512(hay, hay_len, needle, nlen);
    }
    if (nlen >= 5 && nlen <= 8) {
        /* On Zen 5, 128B/iter carry-borrow u32 dual-probe avoids vextracti64x4 + line-skip overhead. */
        return bgrep_count_pair_u32_avx2(hay, hay_len, needle, nlen, k1, k2);
    }
    if (nlen >= 9 && nlen <= 16) {
        /* 0B-stack EVEX.512 prefix streak counter for timestamp/prefix-anchored dense logs,
         * falling back seamlessly at the first non-prefix line to carry-borrow u64 dual-probe. */
        uint64_t prefix_cnt = 0;
        if (hay_len >= 256u && memcmp(hay, needle, nlen) == 0) {
            uint64_t resume = 0;
            prefix_cnt = bgrep_prefix_u64_avx512(hay, hay_len, needle, nlen, &resume, 1);
            if (resume >= hay_len) return prefix_cnt;
            hay += resume;
            hay_len -= resume;
            if (hay_len < nlen) return prefix_cnt;
        }
        return prefix_cnt + bgrep_count_pair_u64_avx2(hay, hay_len, needle, nlen, k1, k2);
    }
    return bgrep_count_pair_gen_avx512(hay, hay_len, needle, nlen, k1, k2);
}

/*
 * Adaptive rare-byte prefilter driving the 0B-stack Lean-certified
 * `bgrep_find_byte_avx512` (256 B/iter ZMM scan).
 * For absent and rare queries this sustains peak AVX-512 DRAM bandwidth;
 * if candidate density exceeds ~1 per 2 KiB after 8 events, it seamlessly
 * hands off the remaining suffix at an exact line boundary to the dense
 * AVX-512 line counter without double-counting or re-scanning.
 */
static uint64_t bgrep_rare_avx512_adaptive(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t rk
) {
    uint8_t rare_byte = needle[rk];
    size_t tail = nlen - 1 - rk;
    size_t end = hay_len - tail;
    size_t line_start = 0;
    size_t pos = rk;
    uint64_t count = 0;
    uint64_t events = 0;

    while (pos < end) {
        size_t rem = end - pos;
        size_t rel = bgrep_find_byte_avx512(hay + pos, rem, rare_byte);
        if (rel >= rem) break;
        size_t hit = pos + rel;
        size_t cand = hit - rk;

        if (memcmp(hay + cand, needle, nlen) == 0) {
            count++;
            size_t after = cand + nlen;
            if (after >= hay_len) break;
            size_t nl_rem = hay_len - after;
            size_t nl_rel = bgrep_find_byte_avx512(hay + after, nl_rem, (uint8_t)'\n');
            if (nl_rel >= nl_rem) break;
            line_start = after + nl_rel + 1;
            pos = line_start + rk;
        } else {
            pos = hit + 1;
        }

        events++;
        if (events >= 8 && (pos >> 13) < events) {
            return count + bgrep_dispatch_dense_avx512(
                hay + line_start, hay_len - line_start, needle, nlen, k1, k2
            );
        }
    }
    return count;
}

uint64_t bgrep_mallow_count_lit_lines(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t single_k
) {
    uint32_t tier = bgrep_mallow_active_tier();
    if (tier == 0u) return UINT64_MAX;
    if (nlen == 0 || hay_len < nlen) return 0u;

#if defined(__linux__)
    /* Prefault large read-only mappings in one kernel pass to eliminate 12k+ minor page faults. */
    if (hay_len >= (1u << 20) && (((uintptr_t)hay & 4095u) == 0)) {
        (void)madvise((void *)hay, hay_len, MADV_POPULATE_READ);
    }
#endif

    if (tier == 3u) {
        if (single_k < nlen && (hay_len - nlen + 1) >= 4096) {
            return bgrep_rare_avx512_adaptive(hay, hay_len, needle, nlen, k1, k2, single_k);
        }
        return bgrep_dispatch_dense_avx512(hay, hay_len, needle, nlen, k1, k2);
    }

    if (tier == 2u) {
        if (single_k < nlen && (hay_len - nlen + 1) >= 128) {
            uint64_t r = bgrep_count_rare_avx2(hay, hay_len, needle, nlen, single_k);
            if (r != UINT64_MAX) return r;
        }
        if (nlen >= 4 && nlen <= 8) {
            return bgrep_count_pair_u32_avx2(hay, hay_len, needle, nlen, k1, k2);
        }
        if (nlen >= 9 && nlen <= 16) {
            return bgrep_count_pair_u64_avx2(hay, hay_len, needle, nlen, k1, k2);
        }
        return bgrep_count_pair_gen_avx2(hay, hay_len, needle, nlen, k1, k2);
    }

    return bgrep_count_lit_lines_base(hay, hay_len, needle, nlen, k1, k2);
}
