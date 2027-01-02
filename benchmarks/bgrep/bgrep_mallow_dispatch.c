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

/* Lean-certified Mallow EVEX.512 kernels (bgrep_avx512.o) */
extern uint64_t bgrep_find_byte_avx512(const uint8_t *hay, size_t hay_len, uint8_t c);
extern uint64_t bgrep_prefix_u64_avx512(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *shi, size_t shi_len,
    uint64_t w0, uint64_t w1, uint64_t m,
    uint64_t *out_at, size_t out_len
);
extern uint64_t bgrep_short_pair_avx512(
    const uint8_t *sa, size_t sa_len,
    const uint8_t *sb, size_t sb_len,
    uint8_t c1, uint8_t c2
);

/* Lean-certified Mallow AVX2+BMI2 kernels (bgrep_avx2.o; shared by AVX2 and AVX-512 tiers) */
extern uint64_t bgrep_find_byte_avx2(const uint8_t *hay, size_t hay_len, uint8_t c);
extern uint64_t bgrep_find_pair_avx2(
    const uint8_t *sa, size_t sa_len,
    const uint8_t *sb, size_t sb_len,
    uint8_t c1, uint8_t c2
);
extern uint64_t bgrep_prefix_u64_avx2(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *shi, size_t shi_len,
    uint64_t w0, uint64_t w1, uint64_t m,
    uint64_t *out_at, size_t out_len
);
extern uint64_t bgrep_count_m3_avx2(
    const uint8_t *s0, size_t s0_len,
    const uint8_t *s1, size_t s1_len,
    const uint8_t *s2, size_t s2_len,
    uint64_t c_packed
);
extern uint64_t bgrep_count_m4_dense_avx2(
    const uint8_t *s0, size_t s0_len,
    const uint8_t *s1, size_t s1_len,
    const uint8_t *s2, size_t s2_len,
    const uint8_t *s3, size_t s3_len,
    uint64_t c_packed
);
extern uint64_t bgrep_count_m4_adapt_avx2(
    const uint8_t *s0, size_t s0_len,
    const uint8_t *sa, size_t sa_len,
    const uint8_t *sb, size_t sb_len,
    const uint8_t *sr1, size_t sr1_len,
    const uint8_t *sr2, size_t sr2_len,
    uint64_t c_packed
);
extern uint64_t bgrep_count_m5_adapt_avx2(
    const uint8_t *s0, size_t s0_len,
    const uint8_t *sa, size_t sa_len,
    const uint8_t *sb, size_t sb_len,
    const uint8_t *sr1, size_t sr1_len,
    const uint8_t *sr2, size_t sr2_len,
    const uint8_t *sr3, size_t sr3_len,
    uint64_t c_packed
);
extern uint64_t bgrep_count_pair_u32_avx2(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *sa, size_t sa_len,
    const uint8_t *sb, size_t sb_len,
    const uint8_t *shi, size_t shi_len,
    uint32_t n_lo, uint32_t n_hi, uint64_t c12_packed
);
extern uint64_t bgrep_count_pair_u64_avx2(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *sa, size_t sa_len,
    const uint8_t *sb, size_t sb_len,
    const uint8_t *shi, size_t shi_len,
    uint64_t n_lo, uint64_t n_hi, uint64_t c12_packed
);
extern uint64_t bgrep_count_pair_gen_avx2(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    const uint8_t *sa, size_t sa_len,
    const uint8_t *sb, size_t sb_len,
    uint64_t c12_packed
);

/* Lean-certified baseline x86-64 SWAR kernel (bgrep_base.o) */
extern uint64_t bgrep_count_lit_lines_base(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2
);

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

static inline uint32_t rd_u32_le(const uint8_t *p) {
    uint32_t v;
    memcpy(&v, p, 4);
    return v;
}

static inline uint64_t rd_u64_le(const uint8_t *p) {
    uint64_t v;
    memcpy(&v, p, 8);
    return v;
}

static inline uint64_t bgrep_dispatch_simd(
    uint32_t tier,
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2,
    int known_dense
) {
    if (hay_len < nlen) return 0u;
    size_t starts = hay_len - nlen + 1u;

    if (nlen == 1u) {
        k1 = 0u;
        k2 = 0u;
    } else if (k1 >= nlen || k2 >= nlen || k1 == k2) {
        k1 = 0u;
        k2 = nlen - 1u;
    }

    /* Fast 1-shot EVEX masked ZMM prefilter for short buffers (< 64 starts, e.g. 10k tree/ files). */
    if (tier == 3u && starts < 64u) {
        uint64_t mask = bgrep_short_pair_avx512(
            hay + k1, starts, hay + k2, starts, needle[k1], needle[k2]
        );
        if (mask == 0u) return 0u;
    }

    if (nlen == 3u) {
        uint64_t pk = (uint64_t)needle[0]
                    | ((uint64_t)needle[1] << 8)
                    | ((uint64_t)needle[2] << 16);
        return bgrep_count_m3_avx2(hay, starts, hay + 1, starts, hay + 2, starts, pk);
    }

    if (nlen == 4u) {
        if (known_dense) {
            uint64_t pk = (uint64_t)needle[0]
                        | ((uint64_t)needle[1] << 8)
                        | ((uint64_t)needle[2] << 16)
                        | ((uint64_t)needle[3] << 24);
            return bgrep_count_m4_dense_avx2(
                hay, starts, hay + 1, starts, hay + 2, starts, hay + 3, starts, pk
            );
        }
        uint64_t kr1 = 0u;
        while (kr1 == k1 || kr1 == k2) kr1++;
        uint64_t kr2 = 6u - k1 - k2 - kr1;
        uint64_t pk = (uint64_t)needle[k1]
                    | ((uint64_t)needle[k2] << 8)
                    | ((uint64_t)needle[kr1] << 16)
                    | ((uint64_t)needle[kr2] << 24);
        /* For large buffers with unknown density, probe the first line-aligned ~4 KiB:
         * if hit density exceeds 1 per 256B, run the 0-branch dense 4-byte kernel on the suffix. */
        if (hay_len >= 16384u) {
            const uint8_t *nl = (const uint8_t *)memchr(hay + 4096u, '\n', 4096u);
            if (nl != NULL) {
                size_t split = (size_t)(nl - hay) + 1u;
                size_t ps = split - 3u;
                uint64_t pc = bgrep_count_m4_adapt_avx2(
                    hay, ps, hay + k1, ps, hay + k2, ps, hay + kr1, ps, hay + kr2, ps, pk
                );
                const uint8_t *rem = hay + split;
                size_t rem_len = hay_len - split;
                if (rem_len < 4u) return pc;
                size_t rs = rem_len - 3u;
                if (pc >= 16u && (split >> 8) <= pc) {
                    uint64_t dpk = (uint64_t)needle[0]
                                 | ((uint64_t)needle[1] << 8)
                                 | ((uint64_t)needle[2] << 16)
                                 | ((uint64_t)needle[3] << 24);
                    return pc + bgrep_count_m4_dense_avx2(
                        rem, rs, rem + 1, rs, rem + 2, rs, rem + 3, rs, dpk
                    );
                }
                return pc + bgrep_count_m4_adapt_avx2(
                    rem, rs, rem + k1, rs, rem + k2, rs, rem + kr1, rs, rem + kr2, rs, pk
                );
            }
        }
        return bgrep_count_m4_adapt_avx2(
            hay, starts, hay + k1, starts, hay + k2, starts, hay + kr1, starts, hay + kr2, starts, pk
        );
    }

    if (nlen == 5u) {
        uint64_t rem_idx[3];
        int ri = 0;
        for (uint64_t idx = 0u; idx < 5u; idx++) {
            if (idx != k1 && idx != k2) rem_idx[ri++] = idx;
        }
        uint64_t pk = (uint64_t)needle[k1]
                    | ((uint64_t)needle[k2] << 8)
                    | ((uint64_t)needle[rem_idx[0]] << 16)
                    | ((uint64_t)needle[rem_idx[1]] << 24)
                    | ((uint64_t)needle[rem_idx[2]] << 32);
        return bgrep_count_m5_adapt_avx2(
            hay, starts,
            hay + k1, starts, hay + k2, starts,
            hay + rem_idx[0], starts, hay + rem_idx[1], starts, hay + rem_idx[2], starts,
            pk
        );
    }

    if (nlen >= 6u && nlen <= 8u) {
        uint32_t n_lo = rd_u32_le(needle);
        uint32_t n_hi = rd_u32_le(needle + (nlen - 4u));
        uint64_t c12 = (uint64_t)needle[k1] | ((uint64_t)needle[k2] << 8);
        return bgrep_count_pair_u32_avx2(
            hay, hay_len,
            hay + k1, starts, hay + k2, starts,
            hay + (nlen - 4u), hay_len - (nlen - 4u),
            n_lo, n_hi, c12
        );
    }

    if (nlen >= 9u && nlen <= 16u) {
        uint64_t prefix_cnt = 0u;
        uint64_t n_lo = rd_u64_le(needle);
        uint64_t n_hi = rd_u64_le(needle + (nlen - 8u));
        if (hay_len >= 256u && rd_u64_le(hay) == n_lo && rd_u64_le(hay + (nlen - 8u)) == n_hi) {
            uint64_t resume = 0u;
            if (tier == 3u) {
                prefix_cnt = bgrep_prefix_u64_avx512(
                    hay, hay_len, hay + (nlen - 8u), hay_len - (nlen - 8u),
                    n_lo, n_hi, nlen, &resume, 1u
                );
            } else {
                prefix_cnt = bgrep_prefix_u64_avx2(
                    hay, hay_len, hay + (nlen - 8u), hay_len - (nlen - 8u),
                    n_lo, n_hi, nlen, &resume, 1u
                );
            }
            if (resume >= hay_len) return prefix_cnt;
            hay += resume;
            hay_len -= resume;
            if (hay_len < nlen) return prefix_cnt;
            starts = hay_len - nlen + 1u;
        }
        uint64_t c12 = (uint64_t)needle[k1] | ((uint64_t)needle[k2] << 8);
        return prefix_cnt + bgrep_count_pair_u64_avx2(
            hay, hay_len,
            hay + k1, starts, hay + k2, starts,
            hay + (nlen - 8u), hay_len - (nlen - 8u),
            n_lo, n_hi, c12
        );
    }

    uint64_t c12 = (uint64_t)needle[k1] | ((uint64_t)needle[k2] << 8);
    return bgrep_count_pair_gen_avx2(
        hay, hay_len, needle, nlen, hay + k1, starts, hay + k2, starts, c12
    );
}

/*
 * Adaptive 2-byte dual-probe prefilter driving the 0B-stack Lean-certified pair finder
 * (`bgrep_find_pair_avx2` at 256 B/iter, 1 vpmovmskb/256 B, ~74 GB/s on Zen 5).
 * Sustains peak bandwidth on absent/rare queries and sparse multi-file repos without false
 * single-byte bailouts; if candidate density exceeds 1 per 8 KiB after 8 events, seamlessly
 * hands off from `resume` (ZERO bytes rescanned!) to the SIMD line-counter, passing
 * `known_dense` when true hits exceed 1 per 256 B.
 */
static uint64_t bgrep_rare_pair_adaptive(
    uint32_t tier,
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2
) {
    uint8_t c1 = needle[k1];
    uint8_t c2 = needle[k2];
    size_t starts = hay_len - nlen + 1u;
    size_t line_start = 0u;
    size_t pos = 0u;
    uint64_t count = 0u;
    uint64_t events = 0u;

    while (pos < starts) {
        size_t rem = starts - pos;
        size_t rel = bgrep_find_pair_avx2(hay + pos + k1, rem, hay + pos + k2, rem, c1, c2);
        if (rel >= rem) break;
        size_t cand = pos + rel;

        if (memcmp(hay + cand, needle, nlen) == 0) {
            count++;
            size_t after = cand + nlen;
            if (after >= hay_len) break;
            size_t nl_rem = hay_len - after;
            size_t nl_rel = (tier == 3u)
                ? bgrep_find_byte_avx512(hay + after, nl_rem, (uint8_t)'\n')
                : bgrep_find_byte_avx2(hay + after, nl_rem, (uint8_t)'\n');
            if (nl_rel >= nl_rem) break;
            line_start = after + nl_rel + 1u;
            pos = line_start;
        } else {
            pos = cand + 1u;
        }

        events++;
        if (events >= 8u && (pos >> 13) < events) {
            size_t resume = (cand + 1u > line_start) ? (cand + 1u) : line_start;
            if (resume >= hay_len) break;
            int known_dense = (count >= 4u && (pos >> 8) <= count);
            return count + bgrep_dispatch_simd(
                tier, hay + resume, hay_len - resume, needle, nlen, k1, k2, known_dense
            );
        }
    }
    return count;
}

/* Single-byte adaptive prefilter for 1-byte needles (512 B/iter ZMM or 256 B/iter YMM). */
static uint64_t bgrep_rare_byte_adaptive(
    uint32_t tier,
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle
) {
    uint8_t rare_byte = needle[0];
    size_t line_start = 0u;
    size_t pos = 0u;
    uint64_t count = 0u;
    uint64_t events = 0u;

    while (pos < hay_len) {
        size_t rem = hay_len - pos;
        size_t rel = (tier == 3u)
            ? bgrep_find_byte_avx512(hay + pos, rem, rare_byte)
            : bgrep_find_byte_avx2(hay + pos, rem, rare_byte);
        if (rel >= rem) break;
        size_t hit = pos + rel;

        count++;
        size_t after = hit + 1u;
        if (after >= hay_len) break;
        size_t nl_rem = hay_len - after;
        size_t nl_rel = (tier == 3u)
            ? bgrep_find_byte_avx512(hay + after, nl_rem, (uint8_t)'\n')
            : bgrep_find_byte_avx2(hay + after, nl_rem, (uint8_t)'\n');
        if (nl_rel >= nl_rem) break;
        line_start = after + nl_rel + 1u;
        pos = line_start;

        events++;
        if (events >= 8u && (pos >> 13) < events) {
            if (line_start >= hay_len) break;
            return count + bgrep_dispatch_simd(
                tier, hay + line_start, hay_len - line_start, needle, 1u, 0u, 0u, 1
            );
        }
    }
    return count;
}

size_t bgrep_mallow_find_nul(uint32_t tier, const uint8_t *buf, size_t len) {
    if (len == 0u) return 0u;
    if (tier == 3u) return (size_t)bgrep_find_byte_avx512(buf, len, 0u);
    if (tier == 2u) return (size_t)bgrep_find_byte_avx2(buf, len, 0u);
    const uint8_t *p = (const uint8_t *)memchr(buf, 0, len);
    return p ? (size_t)(p - buf) : len;
}

uint64_t bgrep_mallow_count_lit_lines_tier(
    uint32_t tier,
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t single_k
) {
    if (tier == 0u) return UINT64_MAX;
    if (nlen == 0u || hay_len < nlen) return 0u;

    if (tier >= 2u) {
        if (nlen == 1u) {
            if (single_k == 0u && hay_len >= 256u) {
                return bgrep_rare_byte_adaptive(tier, hay, hay_len, needle);
            }
            return bgrep_dispatch_simd(tier, hay, hay_len, needle, 1u, 0u, 0u, 0);
        }
        if (k1 >= nlen || k2 >= nlen || k1 == k2) {
            k1 = 0u;
            k2 = nlen - 1u;
        }
        /* Check col-0 prefix streak first for 8..16B needles on >=256B buffers (e.g. log timestamps). */
        if (nlen >= 8u && nlen <= 16u && hay_len >= 256u) {
            uint64_t n_lo = rd_u64_le(needle);
            uint64_t n_hi = rd_u64_le(needle + (nlen - 8u));
            if (rd_u64_le(hay) == n_lo && rd_u64_le(hay + (nlen - 8u)) == n_hi) {
                uint64_t resume = 0u;
                uint64_t prefix_cnt = (tier == 3u)
                    ? bgrep_prefix_u64_avx512(
                        hay, hay_len, hay + (nlen - 8u), hay_len - (nlen - 8u),
                        n_lo, n_hi, nlen, &resume, 1u
                    )
                    : bgrep_prefix_u64_avx2(
                        hay, hay_len, hay + (nlen - 8u), hay_len - (nlen - 8u),
                        n_lo, n_hi, nlen, &resume, 1u
                    );
                if (resume >= hay_len) return prefix_cnt;
                hay += resume;
                hay_len -= resume;
                if (hay_len < nlen) return prefix_cnt;
                if ((hay_len - nlen + 1u) >= 64u) {
                    return prefix_cnt + bgrep_rare_pair_adaptive(tier, hay, hay_len, needle, nlen, k1, k2);
                }
                return prefix_cnt + bgrep_dispatch_simd(tier, hay, hay_len, needle, nlen, k1, k2, 0);
            }
        }
        if ((hay_len - nlen + 1u) >= 64u) {
            return bgrep_rare_pair_adaptive(tier, hay, hay_len, needle, nlen, k1, k2);
        }
        return bgrep_dispatch_simd(tier, hay, hay_len, needle, nlen, k1, k2, 0);
    }

    return bgrep_count_lit_lines_base(hay, hay_len, needle, nlen, k1, k2);
}

uint64_t bgrep_mallow_count_lit_lines(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t single_k
) {
    uint32_t tier = bgrep_mallow_active_tier();
    if (tier == 0u) return UINT64_MAX;
    if (nlen == 0u || hay_len < nlen) return 0u;

#if defined(__linux__)
    /* Prefault large read-only mappings once to avoid per-page fault overhead without re-walking warm resident buffers. */
    static __thread const uint8_t *g_last_prefault_ptr = NULL;
    static __thread size_t g_last_prefault_len = 0u;
    if (hay_len >= (1u << 20) && (((uintptr_t)hay & 4095u) == 0u) &&
        (hay != g_last_prefault_ptr || hay_len != g_last_prefault_len)) {
        (void)madvise((void *)hay, hay_len, MADV_POPULATE_READ);
        g_last_prefault_ptr = hay;
        g_last_prefault_len = hay_len;
    }
#endif

    return bgrep_mallow_count_lit_lines_tier(tier, hay, hay_len, needle, nlen, k1, k2, single_k);
}
