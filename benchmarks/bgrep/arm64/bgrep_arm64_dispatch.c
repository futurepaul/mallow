/*
 * ARM64 NEON runtime dispatcher for Lean-certified Mallow bgrep kernels.
 *
 * Keeps bgrep's exact literal-counting ABI and pure-Blood fallback intact:
 *   MALLOW_BGREP=0                -> disable Mallow acceleration (pure-Blood fallback)
 *   MALLOW_CPU_TIER=auto|neon|scalar|blood
 *
 * Thread-safe: each call uses its own 16-byte aligned stack scratch struct.
 */
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

typedef struct __attribute__((aligned(16))) {
    uint64_t lo;
    uint64_t hi;
    uint64_t lo2;
    uint64_t hi2;
} bgrep_arm64_scratch_t;

/* Lean-certified Mallow ARM64 NEON kernels (bgrep_arm64.o) */
extern uint64_t bgrep_find_byte_arm64(
    const uint8_t *hay, size_t hay_len,
    uint8_t c,
    bgrep_arm64_scratch_t *sc
);
extern uint64_t bgrep_count_rare_u32_arm64(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t rk,
    bgrep_arm64_scratch_t *sc
);
extern uint64_t bgrep_count_m4_arm64(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    bgrep_arm64_scratch_t *sc
);
extern uint64_t bgrep_count_pair_u32_arm64(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2,
    bgrep_arm64_scratch_t *sc
);
extern uint64_t bgrep_prefix_u64_arm64(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t *out_at, size_t out_len,
    bgrep_arm64_scratch_t *sc
);
extern uint64_t bgrep_count_pair_u64_arm64(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2,
    bgrep_arm64_scratch_t *sc
);
extern uint64_t bgrep_count_pair_gen_arm64(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2,
    bgrep_arm64_scratch_t *sc
);

/* Tier IDs: 0=blood-fallback/scalar, 1=arm64-neon */
static int g_cached_tier = -1;

static uint32_t detect_hw_tier(void) {
#if defined(__aarch64__) || defined(_M_ARM64)
    /* NEON (AdvSIMD) is mandatory in AArch64 (ARMv8-A and all Apple Silicon). */
    return 1u;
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
        } else if (strcmp(req, "neon") == 0 || strcmp(req, "arm64") == 0) {
            sel = hw >= 1u ? 1u : 0u;
        }
    }
    __atomic_store_n(&g_cached_tier, (int)sel, __ATOMIC_RELAXED);
    return sel;
}

static inline uint64_t bgrep_dispatch_dense_arm64(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2,
    int prefer_branchless_m4,
    bgrep_arm64_scratch_t *sc
) {
    if (hay_len < nlen) return 0u;
    if (nlen == 4 && prefer_branchless_m4 && hay_len >= 132u) {
        /* Double-buffered 128 B/iter single-load branchless counter (24.2 GB/s on M4 Pro). */
        return bgrep_count_m4_arm64(hay, hay_len, needle, nlen, sc);
    }
    if (nlen >= 4 && nlen <= 8) {
        /* Zero-reload 128 B/iter dual-probe carry-borrow counter (37.7 GB/s on M4 Pro). */
        return bgrep_count_pair_u32_arm64(hay, hay_len, needle, nlen, k1, k2, sc);
    }
    if (nlen >= 9 && nlen <= 16) {
        /* Double-buffered 128 B/iter col-0 prefix streak fast path for timestamp-anchored
         * logs, falling back seamlessly at the first non-prefix line to NEON dual-probe. */
        uint64_t prefix_cnt = 0;
        if (hay_len >= 256u && memcmp(hay, needle, nlen) == 0) {
            uint64_t resume = 0;
            prefix_cnt = bgrep_prefix_u64_arm64(hay, hay_len, needle, nlen, &resume, 1, sc);
            if (resume >= hay_len) return prefix_cnt;
            hay += resume;
            hay_len -= resume;
            if (hay_len < nlen) return prefix_cnt;
        }
        return prefix_cnt + bgrep_count_pair_u64_arm64(hay, hay_len, needle, nlen, k1, k2, sc);
    }
    return bgrep_count_pair_gen_arm64(hay, hay_len, needle, nlen, k1, k2, sc);
}

/*
 * Adaptive rare-byte prefilter driving the 0B-stack Lean-certified
 * `bgrep_find_byte_arm64` (512 B/iter Apple Silicon NEON scan, ~123 GB/s L2).
 *
 * - On absent/ultra-rare needles, scans straight through at ~123 GB/s L2.
 * - Once a rare byte is confirmed genuinely sparse (skip >= 4 KiB) for 4..8B needles,
 *   hands off to the self-contained `bgrep_count_rare_u32_arm64` (~93 GB/s, zero C round-trips).
 * - If the primary rare byte hits dense false positives (e.g. 'D' in "NEEDLE_A" hitting
 *   "DEBUG" lines), switches once to the alternate probe byte (k2) at an exact line boundary
 *   before falling back to the dense ARM64 NEON carry-borrow line counter.
 */
static uint64_t bgrep_rare_arm64_adaptive(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t rk,
    bgrep_arm64_scratch_t *sc
) {
    uint64_t alt_k = (rk == k1) ? k2 : k1;
    int tried_alt = (alt_k >= nlen || alt_k == rk || needle[alt_k] == needle[rk]);
    uint8_t rare_byte = needle[rk];
    size_t tail = nlen - 1 - rk;
    size_t end = hay_len - tail;
    size_t line_start = 0;
    size_t phase_start = 0;
    size_t pos = rk;
    uint64_t count = 0;
    uint64_t events = 0;
    uint64_t phase_hits = 0;

    while (pos < end) {
        size_t rem = end - pos;
        size_t rel = (size_t)bgrep_find_byte_arm64(hay + pos, rem, rare_byte, sc);
        if (rel >= rem) break;
        size_t hit = pos + rel;
        size_t cand = hit - rk;

        if (memcmp(hay + cand, needle, nlen) == 0) {
            count++;
            phase_hits++;
            size_t after = cand + nlen;
            if (after >= hay_len) break;
            size_t nl_rem = hay_len - after;
            size_t nl_rel = (size_t)bgrep_find_byte_arm64(hay + after, nl_rem, (uint8_t)'\n', sc);
            if (nl_rel >= nl_rem) break;
            line_start = after + nl_rel + 1;
            pos = line_start + rk;

            /* Confirmed genuinely sparse rare byte (>= 4 KiB skip): finish chunk inline in Mallow! */
            if (rel >= 4096u && nlen >= 4 && nlen <= 8 && hay_len > line_start && (hay_len - line_start) >= 4096u) {
                return count + bgrep_count_rare_u32_arm64(
                    hay + line_start, hay_len - line_start, needle, nlen, rk, sc
                );
            }
        } else {
            pos = hit + 1;
        }

        events++;
        if (events >= 4 && ((pos - phase_start) >> 12) < events) {
            if (!tried_alt && phase_hits <= 1) {
                tried_alt = 1;
                rk = alt_k;
                rare_byte = needle[rk];
                tail = nlen - 1 - rk;
                end = hay_len - tail;
                pos = line_start + rk;
                phase_start = line_start;
                events = 0;
                phase_hits = 0;
                continue;
            }
            /* High true-hit density on 4B literal (e.g. INFO): branchless 128B single-load counter.
             * Moderate/sparse density (e.g. ERROR): zero-reload 128B dual-probe counter. */
            int prefer_m4 = (phase_hits >= 2) && ((pos - phase_start) < 2048u);
            return count + bgrep_dispatch_dense_arm64(
                hay + line_start, hay_len - line_start, needle, nlen, k1, k2, prefer_m4, sc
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

    bgrep_arm64_scratch_t sc = {0, 0, 0, 0};

    if (single_k < nlen && (hay_len - nlen + 1) >= 4096) {
        return bgrep_rare_arm64_adaptive(hay, hay_len, needle, nlen, k1, k2, single_k, &sc);
    }
    return bgrep_dispatch_dense_arm64(hay, hay_len, needle, nlen, k1, k2, 1, &sc);
}
