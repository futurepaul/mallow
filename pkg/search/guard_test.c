// Guard-page verification test for Mallow pkg/search across ALL CPU tiers (scalar, base, avx2, avx512)
// PLUS live NVIDIA PTX GPU bit-exact parity verification.
// Exercises odd lengths 0..129 (plus 130..515) flush against both leading and trailing PROT_NONE pages
// for all 4 exported procs: mw_memchr_u8, mw_count_byte_u8, mw_find_literal_u8, mw_count_matching_lines_u8.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "include/mallow_search.h"
#include "vendor/search_pack.h"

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

static int run_guard_suite(uint32_t tier, int leading, uint64_t *calls_out) {
    uint8_t *hmap = mmap(NULL, 2 * PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *nmap = mmap(NULL, 2 * PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (hmap == MAP_FAILED || nmap == MAP_FAILED) return 1;
    if (mprotect(hmap + (leading ? 0 : PAGE), PAGE, PROT_NONE)) return 2;
    if (mprotect(nmap + (leading ? 0 : PAGE), PAGE, PROT_NONE)) return 3;

    uint8_t *hpage = hmap + (leading ? PAGE : 0);
    uint8_t *npage = nmap + (leading ? PAGE : 0);
    uint64_t calls = 0;

    for (size_t n = 0; n <= 129; ++n) {
        uint8_t *hay = hpage + (leading ? 0 : PAGE - n);
        memset(hpage, 0x55, PAGE);
        for (size_t i = 0; i < n; ++i) {
            hay[i] = (uint8_t)('a' + (i % 13));
        }

        uint64_t got = mw_memchr_u8_tier(hay, n, 0xAA, tier);
        uint64_t exp = ref_memchr(hay, n, 0xAA);
        ++calls;
        if (got != exp) {
            fprintf(stderr, "FAIL tier=%s memchr absent leading=%d n=%zu got=%llu exp=%llu\n",
                    mw_search_tier_name(tier), leading, n, (unsigned long long)got, (unsigned long long)exp);
            return 10;
        }
        got = mw_count_byte_u8_tier(hay, n, 0xAA, tier);
        exp = ref_count_byte(hay, n, 0xAA);
        ++calls;
        if (got != exp) {
            fprintf(stderr, "FAIL tier=%s count absent leading=%d n=%zu got=%llu exp=%llu\n",
                    mw_search_tier_name(tier), leading, n, (unsigned long long)got, (unsigned long long)exp);
            return 11;
        }

        // Also test needle == 0 (catches unmasked zero-fill bugs in AVX-512 masked tails!)
        got = mw_memchr_u8_tier(hay, n, 0x00, tier);
        exp = ref_memchr(hay, n, 0x00);
        ++calls;
        if (got != exp) {
            fprintf(stderr, "FAIL tier=%s memchr zero leading=%d n=%zu got=%llu exp=%llu\n",
                    mw_search_tier_name(tier), leading, n, (unsigned long long)got, (unsigned long long)exp);
            return 14;
        }
        got = mw_count_byte_u8_tier(hay, n, 0x00, tier);
        exp = ref_count_byte(hay, n, 0x00);
        ++calls;
        if (got != exp) {
            fprintf(stderr, "FAIL tier=%s count zero leading=%d n=%zu got=%llu exp=%llu\n",
                    mw_search_tier_name(tier), leading, n, (unsigned long long)got, (unsigned long long)exp);
            return 15;
        }

        for (size_t pos = 0; pos < n; ++pos) {
            hay[pos] = 0xAA;
            got = mw_memchr_u8_tier(hay, n, 0xAA, tier);
            exp = ref_memchr(hay, n, 0xAA);
            ++calls;
            if (got != exp) {
                fprintf(stderr, "FAIL tier=%s memchr pos=%zu leading=%d n=%zu got=%llu exp=%llu\n",
                        mw_search_tier_name(tier), pos, leading, n, (unsigned long long)got, (unsigned long long)exp);
                return 12;
            }
            hay[pos] = (uint8_t)('a' + (pos % 13));
        }

        for (size_t i = 0; i < n; ++i) {
            if ((i % 7) == 3 || i == n - 1) hay[i] = '\n';
        }
        got = mw_count_byte_u8_tier(hay, n, '\n', tier);
        exp = ref_count_byte(hay, n, '\n');
        ++calls;
        if (got != exp) {
            fprintf(stderr, "FAIL tier=%s count_byte leading=%d n=%zu got=%llu exp=%llu\n",
                    mw_search_tier_name(tier), leading, n, (unsigned long long)got, (unsigned long long)exp);
            return 13;
        }
    }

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
            if (nn >= 3 && hn >= nn) {
                hay[0] = ned[0];
                hay[nn - 1] = ned[nn - 1];
                hay[1] = (uint8_t)(ned[1] ^ 1);
            }
            uint64_t got_f = mw_find_literal_u8_tier(hay, hn, ned, nn, tier);
            uint64_t exp_f = ref_find_literal(hay, hn, ned, nn);
            ++calls;
            if (got_f != exp_f) {
                fprintf(stderr, "FAIL tier=%s find_literal(1) leading=%d hn=%zu nn=%zu got=%llu exp=%llu\n",
                        mw_search_tier_name(tier), leading, hn, nn, (unsigned long long)got_f, (unsigned long long)exp_f);
                return 20;
            }
            uint64_t got_l = mw_count_matching_lines_u8_tier(hay, hn, ned, nn, tier);
            uint64_t exp_l = ref_count_matching_lines(hay, hn, ned, nn);
            ++calls;
            if (got_l != exp_l) {
                fprintf(stderr, "FAIL tier=%s count_lines(1) leading=%d hn=%zu nn=%zu got=%llu exp=%llu\n",
                        mw_search_tier_name(tier), leading, hn, nn, (unsigned long long)got_l, (unsigned long long)exp_l);
                return 21;
            }

            if (nn > 0 && hn >= nn) {
                memcpy(hay + (hn - nn), ned, nn);
                got_f = mw_find_literal_u8_tier(hay, hn, ned, nn, tier);
                exp_f = ref_find_literal(hay, hn, ned, nn);
                ++calls;
                if (got_f != exp_f) {
                    fprintf(stderr, "FAIL tier=%s find_literal(end) leading=%d hn=%zu nn=%zu got=%llu exp=%llu\n",
                            mw_search_tier_name(tier), leading, hn, nn, (unsigned long long)got_f, (unsigned long long)exp_f);
                    return 22;
                }
                got_l = mw_count_matching_lines_u8_tier(hay, hn, ned, nn, tier);
                exp_l = ref_count_matching_lines(hay, hn, ned, nn);
                ++calls;
                if (got_l != exp_l) {
                    fprintf(stderr, "FAIL tier=%s count_lines(end) leading=%d hn=%zu nn=%zu got=%llu exp=%llu\n",
                            mw_search_tier_name(tier), leading, hn, nn, (unsigned long long)got_l, (unsigned long long)exp_l);
                    return 23;
                }
            }
        }
    }

    for (size_t hn = 130; hn <= 515; hn += 17) {
        uint8_t *hay = hpage + (leading ? 0 : PAGE - hn);
        for (size_t i = 0; i < hn; ++i) {
            hay[i] = (i % 41 == 40) ? '\n' : 'x';
        }
        const char *pat = "needle";
        size_t nn = strlen(pat);
        uint8_t *ned = npage + (leading ? 0 : PAGE - nn);
        memcpy(ned, pat, nn);
        if (hn > 30) {
            memcpy(hay + 2, pat, nn);
            memcpy(hay + 15, pat, nn);
            memcpy(hay + hn - nn, pat, nn);
        }
        uint64_t got_f = mw_find_literal_u8_tier(hay, hn, ned, nn, tier);
        uint64_t exp_f = ref_find_literal(hay, hn, ned, nn);
        uint64_t got_l = mw_count_matching_lines_u8_tier(hay, hn, ned, nn, tier);
        uint64_t exp_l = ref_count_matching_lines(hay, hn, ned, nn);
        calls += 2;
        if (got_f != exp_f || got_l != exp_l) {
            fprintf(stderr, "FAIL tier=%s multi-match leading=%d hn=%zu find=(%llu/%llu) lines=(%llu/%llu)\n",
                    mw_search_tier_name(tier), leading, hn, (unsigned long long)got_f, (unsigned long long)exp_f,
                    (unsigned long long)got_l, (unsigned long long)exp_l);
            return 30;
        }
    }

    if (munmap(hmap, 2 * PAGE) || munmap(nmap, 2 * PAGE)) return 40;
    *calls_out += calls;
    return 0;
}

static int run_gpu_parity_suite(void) {
    int has_gpu = mw_search_gpu_available();
    printf("GPU probe: available=%d device=\"%s\"\n", has_gpu, mw_search_gpu_device_name());

    const size_t sizes[] = {0, 1, 15, 16, 17, 63, 64, 4095, 4096, 4097, 65537, 262159};
    const char *pats[] = {"", "z", "ab", "xyz", "needle", "LONG_NEEDLE_CROSSING_BOUNDARY_12345"};
    for (size_t si = 0; si < sizeof(sizes) / sizeof(sizes[0]); ++si) {
        size_t n = sizes[si];
        uint8_t *buf = (uint8_t *)malloc(n + 1);
        for (size_t i = 0; i < n; ++i) {
            buf[i] = (i % 97 == 96) ? '\n' : (uint8_t)('a' + (i % 25));
        }
        // Plant matches near start, block boundary (4094), and very end
        const char *pl = "needle";
        if (n >= 10) memcpy(buf + 3, pl, 6);
        if (n >= 4110) memcpy(buf + 4094, pl, 6);
        if (n >= 40) memcpy(buf + n - 6, pl, 6);

        if (mw_memchr_u8_gpu(buf, n, '\n') != ref_memchr(buf, n, '\n')) return 50;
        if (mw_memchr_u8_gpu(buf, n, 0x00) != ref_memchr(buf, n, 0x00)) return 51;
        if (mw_count_byte_u8_gpu(buf, n, '\n') != ref_count_byte(buf, n, '\n')) return 52;
        if (mw_count_byte_u8_gpu(buf, n, 0x00) != ref_count_byte(buf, n, 0x00)) return 53;

        for (size_t pi = 0; pi < sizeof(pats) / sizeof(pats[0]); ++pi) {
            const uint8_t *p = (const uint8_t *)pats[pi];
            size_t pn = strlen(pats[pi]);
            uint64_t gf = mw_find_literal_u8_gpu(buf, n, p, pn);
            uint64_t ef = ref_find_literal(buf, n, p, pn);
            if (gf != ef) {
                fprintf(stderr, "FAIL GPU find n=%zu pat=%s got=%llu exp=%llu\n",
                        n, pats[pi], (unsigned long long)gf, (unsigned long long)ef);
                free(buf);
                return 54;
            }
            uint64_t gl = mw_count_matching_lines_u8_gpu(buf, n, p, pn);
            uint64_t el = ref_count_matching_lines(buf, n, p, pn);
            if (gl != el) {
                fprintf(stderr, "FAIL GPU lines n=%zu pat=%s got=%llu exp=%llu\n",
                        n, pats[pi], (unsigned long long)gl, (unsigned long long)el);
                free(buf);
                return 55;
            }
        }
        free(buf);
    }
    // The PTX kernels need a 16-byte aligned base. The dispatcher must use the
    // CPU for every other haystack address and still return the exact result.
    enum { ALIGN_N = 70000 };
    uint8_t *raw = (uint8_t *)aligned_alloc(64, ALIGN_N + 64);
    if (!raw) return 60;
    for (size_t i = 0; i < ALIGN_N + 64; ++i) raw[i] = (i % 97 == 96) ? '\n' : (uint8_t)('a' + (i % 25));
    memcpy(raw + 65000, "needle", 6);
    const uint8_t *ned = (const uint8_t *)"needle";
    for (size_t off = 0; off <= 17; ++off) {
        const uint8_t *hay = raw + off;
        int want_gpu = has_gpu && off % 16 == 0;
#define CHECK_TIER(call, expected) do { \
            if ((call) != (expected)) return 61; \
            if ((mw_search_pack_active_tier() == MW_TIER_GPU) != want_gpu) { \
                fprintf(stderr, "FAIL offset=%zu ran on %s\n", off, mw_search_pack_tier_name()); \
                return 62; \
            } \
        } while (0)
        CHECK_TIER(mw_memchr_u8_gpu(hay, ALIGN_N, 0x00), ref_memchr(hay, ALIGN_N, 0x00));
        CHECK_TIER(mw_count_byte_u8_gpu(hay, ALIGN_N, '\n'), ref_count_byte(hay, ALIGN_N, '\n'));
        CHECK_TIER(mw_find_literal_u8_gpu(hay, ALIGN_N, ned, 6), ref_find_literal(hay, ALIGN_N, ned, 6));
        CHECK_TIER(mw_count_matching_lines_u8_gpu(hay, ALIGN_N, ned, 6), ref_count_matching_lines(hay, ALIGN_N, ned, 6));
#undef CHECK_TIER
    }
    free(raw);
    printf("PASS requires_align16: offsets 0..17, GPU only at 16-byte aligned addresses\n");
    printf("PASS GPU parity suite (sizes 0..262159, block-boundary crossing matches, graceful fallback)\n");
    return 0;
}

int main(void) {
    if (sysconf(_SC_PAGESIZE) != PAGE) {
        puts("SKIP guard_test (requires 4096-byte pages)");
        return 0;
    }
    printf("pkg/search guard_test: hw_cpu_tier=%s active_cpu_tier=%s\n",
           mw_search_tier_name(mw_search_hw_cpu_tier()),
           mw_search_tier_name(mw_search_cpu_tier()));

    const uint32_t tiers[] = {
        MW_SEARCH_TIER_SCALAR,
        MW_SEARCH_TIER_BASE,
        MW_SEARCH_TIER_AVX2,
        MW_SEARCH_TIER_AVX512,
    };
    uint64_t total_calls = 0;
    for (size_t ti = 0; ti < sizeof(tiers) / sizeof(tiers[0]); ++ti) {
        uint32_t t = tiers[ti];
        for (int leading = 0; leading <= 1; ++leading) {
            int rc = run_guard_suite(t, leading, &total_calls);
            if (rc != 0) return rc;
        }
    }
    printf("PASS %llu guard-page calls across ALL CPU tiers (scalar, base, avx2, avx512; leading & trailing PROT_NONE)\n",
           (unsigned long long)total_calls);

    return run_gpu_parity_suite();
}
