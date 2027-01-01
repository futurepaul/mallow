/*
 * Guard-page & differential parity test harness for Lean-certified ARM64 NEON bgrep kernels.
 *
 * Places every haystack and needle buffer flush against BOTH leading and trailing
 * mprotect(..., PROT_NONE) guard pages (adapting dynamically to macOS 16 KiB or
 * Linux 4 KiB pages) and verifies 0 over-reads and 0 mismatches against an
 * independent scalar reference oracle across:
 *   - All 7 Lean-certified ARM64 NEON kernels directly
 *   - The full bgrep_mallow_count_lit_lines dispatcher
 *   - Every critical boundary length (0, 1, 15, 16, 17, 63, 64, 65, 79, 80, 81,
 *     127, 128, 129, 131, 132, 133, 143, 144, 145, 255, 256, 257, 511, 512, 513)
 *   - 3,000+ randomized fuzz cases (varying needle lengths 1..25, densities, tails)
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef struct __attribute__((aligned(16))) {
    uint64_t lo;
    uint64_t hi;
    uint64_t lo2;
    uint64_t hi2;
} bgrep_arm64_scratch_t;

extern uint64_t bgrep_find_byte_arm64(
    const uint8_t *hay, size_t hay_len, uint8_t c, bgrep_arm64_scratch_t *sc);
extern uint64_t bgrep_count_rare_u32_arm64(
    const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen,
    uint64_t rk, bgrep_arm64_scratch_t *sc);
extern uint64_t bgrep_count_m4_arm64(
    const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen, bgrep_arm64_scratch_t *sc);
extern uint64_t bgrep_count_pair_u32_arm64(
    const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, bgrep_arm64_scratch_t *sc);
extern uint64_t bgrep_prefix_u64_arm64(
    const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen,
    uint64_t *out_at, size_t out_len, bgrep_arm64_scratch_t *sc);
extern uint64_t bgrep_count_pair_u64_arm64(
    const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, bgrep_arm64_scratch_t *sc);
extern uint64_t bgrep_count_pair_gen_arm64(
    const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, bgrep_arm64_scratch_t *sc);

extern uint64_t bgrep_mallow_count_lit_lines(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t single_k);
extern uint32_t bgrep_mallow_active_tier(void);

static uint64_t ref_find_byte(const uint8_t *hay, size_t n, uint8_t c) {
    for (size_t i = 0; i < n; ++i) {
        if (hay[i] == c) return (uint64_t)i;
    }
    return (uint64_t)n;
}

static uint64_t ref_count_lit_lines(const uint8_t *hay, size_t hn, const uint8_t *ned, size_t nn) {
    if (nn == 0 || hn < nn) return 0;
    uint64_t count = 0;
    size_t line_start = 0;
    while (line_start < hn) {
        size_t nl = line_start;
        while (nl < hn && hay[nl] != '\n') ++nl;
        if (nl >= line_start + nn) {
            for (size_t p = line_start; p + nn <= nl; ++p) {
                if (memcmp(hay + p, ned, nn) == 0) {
                    ++count;
                    break;
                }
            }
        }
        if (nl >= hn) break;
        line_start = nl + 1;
    }
    return count;
}

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

static int check_all_kernels(
    const uint8_t *hay, size_t hn,
    const uint8_t *ned, size_t nn,
    uint64_t k1, uint64_t k2, uint64_t single_k,
    int leading, uint64_t *calls_out
) {
    bgrep_arm64_scratch_t sc = {0, 0, 0, 0};
    uint64_t exp = ref_count_lit_lines(hay, hn, ned, nn);

    uint64_t got = bgrep_mallow_count_lit_lines(hay, hn, ned, nn, k1, k2, single_k);
    (*calls_out)++;
    if (got != exp) {
        fprintf(stderr, "FAIL dispatch leading=%d hn=%zu nn=%zu got=%llu exp=%llu\n",
                leading, hn, nn, (unsigned long long)got, (unsigned long long)exp);
        return 1;
    }

    got = bgrep_count_pair_gen_arm64(hay, hn, ned, nn, k1, k2, &sc);
    (*calls_out)++;
    if (got != exp) {
        fprintf(stderr, "FAIL pair_gen leading=%d hn=%zu nn=%zu got=%llu exp=%llu\n",
                leading, hn, nn, (unsigned long long)got, (unsigned long long)exp);
        return 2;
    }

    if (nn == 4) {
        got = bgrep_count_m4_arm64(hay, hn, ned, nn, &sc);
        (*calls_out)++;
        if (got != exp) {
            fprintf(stderr, "FAIL m4 leading=%d hn=%zu got=%llu exp=%llu\n",
                    leading, hn, (unsigned long long)got, (unsigned long long)exp);
            return 3;
        }
    }
    if (nn >= 4 && nn <= 8) {
        got = bgrep_count_pair_u32_arm64(hay, hn, ned, nn, k1, k2, &sc);
        (*calls_out)++;
        if (got != exp) {
            fprintf(stderr, "FAIL pair_u32 leading=%d hn=%zu nn=%zu got=%llu exp=%llu\n",
                    leading, hn, nn, (unsigned long long)got, (unsigned long long)exp);
            return 4;
        }
        got = bgrep_count_rare_u32_arm64(hay, hn, ned, nn, k1, &sc);
        (*calls_out)++;
        if (got != exp) {
            fprintf(stderr, "FAIL rare_u32 leading=%d hn=%zu nn=%zu got=%llu exp=%llu\n",
                    leading, hn, nn, (unsigned long long)got, (unsigned long long)exp);
            return 5;
        }
    }
    if (nn >= 9 && nn <= 16) {
        got = bgrep_count_pair_u64_arm64(hay, hn, ned, nn, k1, k2, &sc);
        (*calls_out)++;
        if (got != exp) {
            fprintf(stderr, "FAIL pair_u64 leading=%d hn=%zu nn=%zu got=%llu exp=%llu\n",
                    leading, hn, nn, (unsigned long long)got, (unsigned long long)exp);
            return 6;
        }
        uint64_t resume = 0;
        uint64_t pcnt = bgrep_prefix_u64_arm64(hay, hn, ned, nn, &resume, 1, &sc);
        (*calls_out)++;
        if (resume > hn) {
            fprintf(stderr, "FAIL prefix_u64 resume OOB leading=%d hn=%zu resume=%llu\n",
                    leading, hn, (unsigned long long)resume);
            return 7;
        }
        uint64_t rest = (resume < hn)
            ? bgrep_count_pair_u64_arm64(hay + resume, hn - resume, ned, nn, k1, k2, &sc)
            : 0;
        (*calls_out)++;
        if (pcnt + rest != exp) {
            fprintf(stderr, "FAIL prefix+pair_u64 leading=%d hn=%zu nn=%zu got=%llu+%llu exp=%llu\n",
                    leading, hn, nn, (unsigned long long)pcnt, (unsigned long long)rest,
                    (unsigned long long)exp);
            return 8;
        }
    }
    return 0;
}

static int run_guard_suite(size_t page, int leading, uint64_t *calls_out) {
    uint8_t *hmap = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    uint8_t *nmap = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (hmap == MAP_FAILED || nmap == MAP_FAILED) {
        perror("mmap");
        return 10;
    }
    if (mprotect(hmap + (leading ? 0 : page), page, PROT_NONE) != 0) {
        perror("mprotect hmap");
        return 11;
    }
    if (mprotect(nmap + (leading ? 0 : page), page, PROT_NONE) != 0) {
        perror("mprotect nmap");
        return 12;
    }

    uint8_t *hpage = hmap + (leading ? page : 0);
    uint8_t *npage = nmap + (leading ? page : 0);
    bgrep_arm64_scratch_t sc = {0, 0, 0, 0};

    /* 1. Exhaustive bgrep_find_byte_arm64 across lengths 0..145 + 511..515 */
    for (size_t n = 0; n <= 145; ++n) {
        uint8_t *hay = hpage + (leading ? 0 : page - n);
        for (size_t i = 0; i < n; ++i) {
            hay[i] = (uint8_t)('a' + (i % 13));
        }
        if (bgrep_find_byte_arm64(hay, n, 0xAA, &sc) != ref_find_byte(hay, n, 0xAA)) return 20;
        if (bgrep_find_byte_arm64(hay, n, 0x00, &sc) != ref_find_byte(hay, n, 0x00)) return 21;
        (*calls_out) += 2;
        for (size_t pos = 0; pos < n; ++pos) {
            hay[pos] = 0xAA;
            uint64_t got = bgrep_find_byte_arm64(hay, n, 0xAA, &sc);
            (*calls_out)++;
            if (got != (uint64_t)pos) {
                fprintf(stderr, "FAIL find_byte leading=%d n=%zu pos=%zu got=%llu\n",
                        leading, n, pos, (unsigned long long)got);
                return 22;
            }
            hay[pos] = (uint8_t)('a' + (pos % 13));
        }
    }
    for (size_t n = 511; n <= 515; ++n) {
        uint8_t *hay = hpage + (leading ? 0 : page - n);
        memset(hay, 'b', n);
        if (bgrep_find_byte_arm64(hay, n, 0xAA, &sc) != (uint64_t)n) return 23;
        (*calls_out)++;
        hay[n - 1] = 0xAA;
        if (bgrep_find_byte_arm64(hay, n, 0xAA, &sc) != (uint64_t)(n - 1)) return 24;
        (*calls_out)++;
    }

    /* 2. Critical edge lengths & needle lengths */
    const size_t edge_lens[] = {
        0, 1, 2, 3, 4, 5, 15, 16, 17, 31, 32, 33,
        63, 64, 65, 79, 80, 81, 127, 128, 129, 131, 132, 133,
        143, 144, 145, 255, 256, 257, 511, 512, 513
    };
    const char *pats[] = {
        "Z", "ab", "fn ", "INFO", "ERROR", "NEEDLE", "NEEDLE_A",
        "2026-12-10", "2026-12-10T12:00", "LONG_NEEDLE_CROSSING_BOUNDARY"
    };
    for (size_t hi = 0; hi < sizeof(edge_lens) / sizeof(edge_lens[0]); ++hi) {
        size_t hn = edge_lens[hi];
        uint8_t *hay = hpage + (leading ? 0 : page - hn);
        for (size_t pi = 0; pi < sizeof(pats) / sizeof(pats[0]); ++pi) {
            size_t nn = strlen(pats[pi]);
            uint8_t *ned = npage + (leading ? 0 : page - nn);
            memcpy(ned, pats[pi], nn);
            uint64_t k1 = 0;
            uint64_t k2 = nn >= 2 ? nn - 1 : 0;

            /* Pattern A: absent */
            for (size_t i = 0; i < hn; ++i) hay[i] = (i % 23 == 22) ? '\n' : 'x';
            int rc = check_all_kernels(hay, hn, ned, nn, k1, k2, nn, leading, calls_out);
            if (rc != 0) return 30 + rc;

            /* Pattern B: match at very end (unterminated tail) */
            if (hn >= nn) {
                memcpy(hay + hn - nn, ned, nn);
                rc = check_all_kernels(hay, hn, ned, nn, k1, k2, 0, leading, calls_out);
                if (rc != 0) return 40 + rc;
            }

            /* Pattern C: prefix-anchored lines + break mid-buffer */
            if (hn >= nn) {
                size_t cur = 0;
                int line_idx = 0;
                while (cur < hn) {
                    if (line_idx % 3 != 2 && cur + nn <= hn) {
                        memcpy(hay + cur, ned, nn);
                        cur += nn;
                    }
                    size_t fill = (line_idx % 5) * 7 + 3;
                    for (size_t k = 0; k < fill && cur < hn; ++k) hay[cur++] = 'q';
                    if (cur < hn) hay[cur++] = '\n';
                    line_idx++;
                }
                rc = check_all_kernels(hay, hn, ned, nn, k1, k2, nn, leading, calls_out);
                if (rc != 0) return 50 + rc;
            }
        }
    }

    /* 3. 1,500 randomized guard-page fuzz cases per side (3,000 total) */
    uint64_t rng = leading ? 0x9E3779B97F4A7C15ULL : 0xD1B54A32D192ED03ULL;
    for (int t = 0; t < 1500; ++t) {
        size_t hn = (size_t)(xorshift64(&rng) % 5200);
        if (hn > page) hn = page;
        size_t nn = 1 + (size_t)(xorshift64(&rng) % 20);
        uint8_t *hay = hpage + (leading ? 0 : page - hn);
        uint8_t *ned = npage + (leading ? 0 : page - nn);

        uint64_t alpha_sz = 2 + (xorshift64(&rng) % 6);
        for (size_t j = 0; j < nn; ++j) {
            ned[j] = (uint8_t)('a' + (xorshift64(&rng) % alpha_sz));
        }
        uint64_t nl_mod = 5 + (xorshift64(&rng) % 90);
        for (size_t i = 0; i < hn; ++i) {
            if ((xorshift64(&rng) % nl_mod) == 0) {
                hay[i] = '\n';
            } else {
                hay[i] = (uint8_t)('a' + (xorshift64(&rng) % alpha_sz));
            }
        }
        size_t plants = (size_t)(xorshift64(&rng) % 6);
        for (size_t p = 0; p < plants && hn >= nn; ++p) {
            size_t off = (size_t)(xorshift64(&rng) % (hn - nn + 1));
            memcpy(hay + off, ned, nn);
        }

        uint64_t k1 = xorshift64(&rng) % nn;
        uint64_t k2 = xorshift64(&rng) % nn;
        uint64_t single_k = (xorshift64(&rng) & 1) ? k1 : nn;

        int rc = check_all_kernels(hay, hn, ned, nn, k1, k2, single_k, leading, calls_out);
        if (rc != 0) return 70 + rc;
    }

    if (munmap(hmap, 2 * page) != 0 || munmap(nmap, 2 * page) != 0) return 99;
    return 0;
}

int main(void) {
    long ps = sysconf(_SC_PAGESIZE);
    if (ps <= 0) return 1;
    size_t page = (size_t)ps;
    printf("ARM64 NEON guard_test: page_size=%zu active_tier=%u\n",
           page, bgrep_mallow_active_tier());

    uint64_t total_calls = 0;
    for (int leading = 0; leading <= 1; ++leading) {
        int rc = run_guard_suite(page, leading, &total_calls);
        if (rc != 0) {
            fprintf(stderr, "GUARD TEST FAILED (rc=%d, leading=%d)\n", rc, leading);
            return rc;
        }
    }
    printf("PASS %llu guard-page kernel calls (leading & trailing PROT_NONE, page=%zuB, 0 mismatches, 0 over-reads)\n",
           (unsigned long long)total_calls, page);
    return 0;
}
