// Guard-page verification test for Mallow pkg/search kernels.
// Exercises odd lengths 0..129 flush against both leading and trailing PROT_NONE pages
// for all 4 exported procs: mw_memchr_u8, mw_count_byte_u8, mw_find_literal_u8,
// and mw_count_matching_lines_u8.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "include/mallow_search.h"

enum { PAGE = 4096 };

static uint64_t ref_memchr(const uint8_t *hay, size_t n, uint8_t needle) {
    for (size_t i = 0; i < n; ++i) {
        if (hay[i] == needle) return (uint64_t)i;
    }
    return (uint64_t)n;
}

static uint64_t ref_count_byte(const uint8_t *hay, size_t n, uint8_t needle) {
    uint64_t c = 0;
    for (size_t i = 0; i < n; ++i) {
        if (hay[i] == needle) ++c;
    }
    return c;
}

static uint64_t ref_find_literal(const uint8_t *hay, size_t hn, const uint8_t *ned, size_t nn) {
    if (nn == 0) return 0;
    if (nn > hn) return (uint64_t)hn;
    for (size_t i = 0; i + nn <= hn; ++i) {
        if (memcmp(hay + i, ned, nn) == 0) return (uint64_t)i;
    }
    return (uint64_t)hn;
}

static uint64_t ref_count_matching_lines(const uint8_t *hay, size_t hn, const uint8_t *ned, size_t nn) {
    if (hn == 0) return 0;
    if (nn == 0) {
        uint64_t c = ref_count_byte(hay, hn, '\n');
        if (hay[hn - 1] != '\n') ++c;
        return c;
    }
    if (nn > hn) return 0;
    uint64_t count = 0;
    size_t cur = 0;
    while (cur < hn) {
        uint64_t rel = ref_find_literal(hay + cur, hn - cur, ned, nn);
        if (rel >= hn - cur) break;
        size_t hit = cur + (size_t)rel;
        ++count;
        size_t nl = hit;
        while (nl < hn && hay[nl] != '\n') ++nl;
        if (nl >= hn) break;
        cur = nl + 1;
    }
    return count;
}

static int run_guard_suite(int leading, uint64_t *calls_out) {
    uint8_t *hmap = mmap(NULL, 2 * PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *nmap = mmap(NULL, 2 * PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (hmap == MAP_FAILED || nmap == MAP_FAILED) return 1;
    if (mprotect(hmap + (leading ? 0 : PAGE), PAGE, PROT_NONE)) return 2;
    if (mprotect(nmap + (leading ? 0 : PAGE), PAGE, PROT_NONE)) return 3;

    uint8_t *hpage = hmap + (leading ? PAGE : 0);
    uint8_t *npage = nmap + (leading ? PAGE : 0);
    uint64_t calls = 0;

    // 1. Test mw_memchr_u8 and mw_count_byte_u8 for every length 0..129
    //    and every hit position (absent, pos=0, pos=n/2, pos=n-1, plus dense pattern).
    for (size_t n = 0; n <= 129; ++n) {
        uint8_t *hay = hpage + (leading ? 0 : PAGE - n);
        memset(hpage, 0x55, PAGE);
        // Fill with deterministic bytes avoiding 0xAA, 0xBB, '\n'
        for (size_t i = 0; i < n; ++i) {
            hay[i] = (uint8_t)('a' + (i % 13));
        }

        // Absent needle
        uint64_t got = mw_memchr_u8(hay, n, 0xAA);
        uint64_t exp = ref_memchr(hay, n, 0xAA);
        ++calls;
        if (got != exp) {
            fprintf(stderr, "FAIL memchr absent leading=%d n=%zu got=%llu exp=%llu\n",
                    leading, n, (unsigned long long)got, (unsigned long long)exp);
            return 10;
        }
        got = mw_count_byte_u8(hay, n, 0xAA);
        exp = ref_count_byte(hay, n, 0xAA);
        ++calls;
        if (got != exp) {
            fprintf(stderr, "FAIL count absent leading=%d n=%zu got=%llu exp=%llu\n",
                    leading, n, (unsigned long long)got, (unsigned long long)exp);
            return 11;
        }

        // Place target at every single index 0..n-1 for exact lane / tzcnt check
        for (size_t pos = 0; pos < n; ++pos) {
            hay[pos] = 0xAA;
            got = mw_memchr_u8(hay, n, 0xAA);
            exp = ref_memchr(hay, n, 0xAA);
            ++calls;
            if (got != exp) {
                fprintf(stderr, "FAIL memchr pos=%zu leading=%d n=%zu got=%llu exp=%llu\n",
                        pos, leading, n, (unsigned long long)got, (unsigned long long)exp);
                return 12;
            }
            hay[pos] = (uint8_t)('a' + (pos % 13));
        }

        // Dense newlines + count_byte_u8
        for (size_t i = 0; i < n; ++i) {
            if ((i % 7) == 3 || i == n - 1) hay[i] = '\n';
        }
        got = mw_count_byte_u8(hay, n, '\n');
        exp = ref_count_byte(hay, n, '\n');
        ++calls;
        if (got != exp) {
            fprintf(stderr, "FAIL count_byte leading=%d n=%zu got=%llu exp=%llu\n",
                    leading, n, (unsigned long long)got, (unsigned long long)exp);
            return 13;
        }
    }

    // 2. Test mw_find_literal_u8 and mw_count_matching_lines_u8 for hay lengths 0..129
    //    and diverse needle lengths (0, 1, 2, 3, 5, 16, 17, 32, 33, 65, 128, 129).
    const size_t ned_lens[] = {0, 1, 2, 3, 5, 16, 17, 32, 33, 65, 128, 129};
    const size_t num_nlens = sizeof(ned_lens) / sizeof(ned_lens[0]);

    for (size_t hn = 0; hn <= 129; ++hn) {
        uint8_t *hay = hpage + (leading ? 0 : PAGE - hn);
        for (size_t i = 0; i < hn; ++i) {
            hay[i] = (i % 19 == 18) ? '\n' : (uint8_t)('a' + (i % 4));
        }

        for (size_t ni = 0; ni < num_nlens; ++ni) {
            size_t nn = ned_lens[ni];
            uint8_t *ned = npage + (leading ? 0 : PAGE - nn);
            for (size_t j = 0; j < nn; ++j) {
                ned[j] = (uint8_t)('a' + ((j + 1) % 4));
            }
            // Also test false-positive first/last matches with mismatched interior
            if (nn >= 3 && hn >= nn) {
                hay[0] = ned[0];
                hay[nn - 1] = ned[nn - 1];
                hay[1] = (uint8_t)(ned[1] ^ 1);
            }
            // Test absent or natural hits
            uint64_t got_f = mw_find_literal_u8(hay, hn, ned, nn);
            uint64_t exp_f = ref_find_literal(hay, hn, ned, nn);
            ++calls;
            if (got_f != exp_f) {
                fprintf(stderr, "FAIL find_literal(1) leading=%d hn=%zu nn=%zu got=%llu exp=%llu\n",
                        leading, hn, nn, (unsigned long long)got_f, (unsigned long long)exp_f);
                return 20;
            }
            uint64_t got_l = mw_count_matching_lines_u8(hay, hn, ned, nn);
            uint64_t exp_l = ref_count_matching_lines(hay, hn, ned, nn);
            ++calls;
            if (got_l != exp_l) {
                fprintf(stderr, "FAIL count_lines(1) leading=%d hn=%zu nn=%zu got=%llu exp=%llu\n",
                        leading, hn, nn, (unsigned long long)got_l, (unsigned long long)exp_l);
                return 21;
            }

            // Plant exact match at end of hay (flush against guard page!)
            if (nn > 0 && hn >= nn) {
                memcpy(hay + (hn - nn), ned, nn);
                got_f = mw_find_literal_u8(hay, hn, ned, nn);
                exp_f = ref_find_literal(hay, hn, ned, nn);
                ++calls;
                if (got_f != exp_f) {
                    fprintf(stderr, "FAIL find_literal(end) leading=%d hn=%zu nn=%zu got=%llu exp=%llu\n",
                            leading, hn, nn, (unsigned long long)got_f, (unsigned long long)exp_f);
                    return 22;
                }
                got_l = mw_count_matching_lines_u8(hay, hn, ned, nn);
                exp_l = ref_count_matching_lines(hay, hn, ned, nn);
                ++calls;
                if (got_l != exp_l) {
                    fprintf(stderr, "FAIL count_lines(end) leading=%d hn=%zu nn=%zu got=%llu exp=%llu\n",
                            leading, hn, nn, (unsigned long long)got_l, (unsigned long long)exp_l);
                    return 23;
                }
            }
        }
    }

    // 3. Test multi-match on same line and larger sizes (130..515) flush against guard pages
    for (size_t hn = 130; hn <= 515; hn += 17) {
        uint8_t *hay = hpage + (leading ? 0 : PAGE - hn);
        for (size_t i = 0; i < hn; ++i) {
            hay[i] = (i % 41 == 40) ? '\n' : 'x';
        }
        const char *pat = "needle";
        size_t nn = strlen(pat);
        uint8_t *ned = npage + (leading ? 0 : PAGE - nn);
        memcpy(ned, pat, nn);
        // Place two matches on line 0, none on line 1, one on last line
        if (hn > 30) {
            memcpy(hay + 2, pat, nn);
            memcpy(hay + 15, pat, nn);
            memcpy(hay + hn - nn, pat, nn);
        }
        uint64_t got_f = mw_find_literal_u8(hay, hn, ned, nn);
        uint64_t exp_f = ref_find_literal(hay, hn, ned, nn);
        uint64_t got_l = mw_count_matching_lines_u8(hay, hn, ned, nn);
        uint64_t exp_l = ref_count_matching_lines(hay, hn, ned, nn);
        calls += 2;
        if (got_f != exp_f || got_l != exp_l) {
            fprintf(stderr, "FAIL multi-match leading=%d hn=%zu find=(%llu/%llu) lines=(%llu/%llu)\n",
                    leading, hn, (unsigned long long)got_f, (unsigned long long)exp_f,
                    (unsigned long long)got_l, (unsigned long long)exp_l);
            return 30;
        }
    }

    if (munmap(hmap, 2 * PAGE) || munmap(nmap, 2 * PAGE)) return 40;
    *calls_out += calls;
    return 0;
}

int main(void) {
    if (!__builtin_cpu_supports("avx2") || !__builtin_cpu_supports("bmi2") ||
        sysconf(_SC_PAGESIZE) != PAGE) {
        puts("SKIP guard_test (requires AVX2, BMI2, 4096-byte pages)");
        return 0;
    }
    uint64_t total_calls = 0;
    for (int leading = 0; leading <= 1; ++leading) {
        int rc = run_guard_suite(leading, &total_calls);
        if (rc != 0) return rc;
    }
    printf("PASS %llu guard-page kernel calls (n=0..129 + multi-block, leading & trailing PROT_NONE)\n",
           (unsigned long long)total_calls);
    return 0;
}
