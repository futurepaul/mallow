// Guard-page verification test for Mallow pkg/bytes across ALL CPU tiers (base, avx2, avx512).
// Exercises lengths 0..1037 flush against both leading and trailing PROT_NONE pages.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "include/mallow_bytes.h"

enum { PAGE = 4096 };

static int run_tier_guard(uint32_t tier, int leading, uint64_t *calls_out) {
    uint8_t *dmap = mmap(NULL, 2 * PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *smap = mmap(NULL, 2 * PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (dmap == MAP_FAILED || smap == MAP_FAILED) return 1;
    if (mprotect(dmap + (leading ? 0 : PAGE), PAGE, PROT_NONE)) return 2;
    if (mprotect(smap + (leading ? 0 : PAGE), PAGE, PROT_NONE)) return 3;

    uint8_t *dpage = dmap + (leading ? PAGE : 0);
    uint8_t *spage = smap + (leading ? PAGE : 0);
    uint64_t calls = 0;

    for (size_t n = 0; n <= 1037; ++n) {
        uint8_t *dst = dpage + (leading ? 0 : PAGE - n);
        uint8_t *src = spage + (leading ? 0 : PAGE - n);
        for (size_t i = 0; i < n; ++i) {
            dst[i] = (uint8_t)((i * 17u + 200u) & 0xFFu);
            src[i] = (uint8_t)((i * 37u + 13u) & 0xFFu);
        }
        mw_add_bytes_tier(dst, n, src, n, tier);
        ++calls;
        for (size_t i = 0; i < n; ++i) {
            uint8_t exp = (uint8_t)(((i * 17u + 200u) + (i * 37u + 13u)) & 0xFFu);
            if (dst[i] != exp) {
                fprintf(stderr, "FAIL tier=%s leading=%d n=%zu idx=%zu got=%u exp=%u\n",
                        mw_bytes_tier_name(tier), leading, n, i, dst[i], exp);
                return 10;
            }
        }
    }

    // Shorter src must leave dst unchanged and never over-read src.
    for (size_t n = 1; n <= 130; ++n) {
        size_t slen = n - 1;
        uint8_t *dst = dpage + (leading ? 0 : PAGE - n);
        uint8_t *src = spage + (leading ? 0 : PAGE - slen);
        for (size_t i = 0; i < n; ++i) dst[i] = (uint8_t)(i ^ 0x5A);
        for (size_t i = 0; i < slen; ++i) src[i] = (uint8_t)(i ^ 0xA5);
        mw_add_bytes_tier(dst, n, src, slen, tier);
        ++calls;
        for (size_t i = 0; i < n; ++i) {
            if (dst[i] != (uint8_t)(i ^ 0x5A)) {
                fprintf(stderr, "FAIL short-src tier=%s leading=%d n=%zu\n",
                        mw_bytes_tier_name(tier), leading, n);
                return 11;
            }
        }
    }

    if (munmap(dmap, 2 * PAGE) || munmap(smap, 2 * PAGE)) return 20;
    *calls_out += calls;
    return 0;
}

int main(void) {
    if (sysconf(_SC_PAGESIZE) != PAGE) {
        puts("SKIP guard_test (requires 4096-byte pages)");
        return 0;
    }
    uint32_t hw = mw_bytes_hw_tier();
    printf("pkg/bytes guard_test: hw_tier=%s active_tier=%s\n",
           mw_bytes_tier_name(hw), mw_bytes_tier_name(mw_bytes_active_tier()));

    const uint32_t tiers[] = { MW_BYTES_TIER_SCALAR, MW_BYTES_TIER_BASE, MW_BYTES_TIER_AVX2, MW_BYTES_TIER_AVX512 };
    uint64_t total_calls = 0;
    for (size_t ti = 0; ti < sizeof(tiers) / sizeof(tiers[0]); ++ti) {
        uint32_t t = tiers[ti];
        for (int leading = 0; leading <= 1; ++leading) {
            int rc = run_tier_guard(t, leading, &total_calls);
            if (rc != 0) return rc;
        }
    }
    printf("PASS %llu guard-page calls across all tiers (n=0..1037, leading & trailing PROT_NONE)\n",
           (unsigned long long)total_calls);
    return 0;
}
