/*
 * Exhaustive differential & guard-page test suite for Mallow pkg/utf8.
 *
 * Build standalone (against C reference):
 *   cc -std=c11 -O2 -Wall -Wextra -Werror test_utf8.c vendor/api.c vendor/utf8_pack_dispatch.c vendor/utf8_*.S -o test_utf8
 *
 * Build with upstream simdutf differential oracle (-DSIMDUTF_REF):
 *   c++ -std=c++20 -O3 -march=native -DSIMDUTF_REF -I<simdutf-dir> -x c++ test_utf8.c -x none ... <simdutf-dir>/simdutf.o -o test_utf8_simdutf
 */
#define _DEFAULT_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "include/mallow_utf8.h"

#ifdef SIMDUTF_REF
#include "simdutf.h"
#endif

static uint64_t ref_validate_with_errors(const uint8_t *src, size_t len) {
    size_t pos = 0;
    while (pos < len) {
        uint8_t b0 = src[pos];
        if (b0 < 0x80u) { pos += 1; continue; }
        if (b0 < 0xC2u) return (uint64_t)pos;
        if (b0 < 0xE0u) {
            if (len - pos >= 2 && (src[pos + 1] & 0xC0u) == 0x80u) { pos += 2; continue; }
            return (uint64_t)pos;
        }
        if (b0 < 0xF0u) {
            if (len - pos >= 3) {
                uint8_t b1 = src[pos + 1], b2 = src[pos + 2];
                if ((b1 & 0xC0u) == 0x80u && (b2 & 0xC0u) == 0x80u) {
                    if ((b0 == 0xE0u && b1 < 0xA0u) || (b0 == 0xEDu && b1 >= 0xA0u)) return (uint64_t)pos;
                    pos += 3; continue;
                }
            }
            return (uint64_t)pos;
        }
        if (b0 <= 0xF4u) {
            if (len - pos >= 4) {
                uint8_t b1 = src[pos + 1], b2 = src[pos + 2], b3 = src[pos + 3];
                if ((b1 & 0xC0u) == 0x80u && (b2 & 0xC0u) == 0x80u && (b3 & 0xC0u) == 0x80u) {
                    if ((b0 == 0xF0u && b1 < 0x90u) || (b0 == 0xF4u && b1 >= 0x90u)) return (uint64_t)pos;
                    pos += 4; continue;
                }
            }
            return (uint64_t)pos;
        }
        return (uint64_t)pos;
    }
    return (uint64_t)len;
}

typedef uint64_t (*val_fn_t)(const uint8_t *, size_t);

typedef struct {
    const char *name;
    val_fn_t validate;
    val_fn_t validate_err;
} tier_entry_t;

#if defined(__aarch64__) || defined(_M_ARM64)
static uint64_t wrap_neon_val(const uint8_t *p, size_t n) {
    uint8_t scratch[16];
    return mw_utf8_validate_neon(p, n, scratch, sizeof(scratch));
}
static uint64_t wrap_neon_err(const uint8_t *p, size_t n) {
    uint8_t scratch[16];
    return mw_utf8_validate_with_errors_neon(p, n, scratch, sizeof(scratch));
}
#endif

static tier_entry_t g_tiers[6];
static size_t g_ntiers = 0;

static void init_tiers(void) {
    g_ntiers = 0;
#if defined(__x86_64__) || defined(_M_X64)
    uint32_t hw = mw_utf8_hw_tier();
    g_tiers[g_ntiers++] = (tier_entry_t){ "scalar", mw_utf8_validate_scalar, mw_utf8_validate_with_errors_scalar };
    if (hw >= MW_UTF8_TIER_AVX2) {
        g_tiers[g_ntiers++] = (tier_entry_t){ "avx2", mw_utf8_validate_avx2, mw_utf8_validate_with_errors_avx2 };
    }
    if (hw >= MW_UTF8_TIER_AVX512) {
        g_tiers[g_ntiers++] = (tier_entry_t){ "avx512", mw_utf8_validate_avx512, mw_utf8_validate_with_errors_avx512 };
    }
#elif defined(__aarch64__) || defined(_M_ARM64)
    g_tiers[g_ntiers++] = (tier_entry_t){ "arm64_swar", mw_utf8_validate_arm64, mw_utf8_validate_with_errors_arm64 };
    g_tiers[g_ntiers++] = (tier_entry_t){ "arm64_neon", wrap_neon_val, wrap_neon_err };
#endif
    g_tiers[g_ntiers++] = (tier_entry_t){ "auto", mw_utf8_validate, mw_utf8_validate_with_errors };
}

static uint64_t g_total_checks = 0;

static void check_buf(const uint8_t *buf, size_t len, const char *ctx) {
    uint64_t exp_off = ref_validate_with_errors(buf, len);
    uint64_t exp_ok = (exp_off == (uint64_t)len) ? 1u : 0u;
#ifdef SIMDUTF_REF
    bool s_ok = simdutf::validate_utf8((const char *)buf, len);
    simdutf::result s_res = simdutf::validate_utf8_with_errors((const char *)buf, len);
    uint64_t s_off = (s_res.error == simdutf::SUCCESS) ? (uint64_t)len : (uint64_t)s_res.count;
    if ((uint64_t)(s_ok ? 1u : 0u) != exp_ok || s_off != exp_off) {
        fprintf(stderr, "REF vs SIMDUTF MISMATCH (%s, len=%zu): ref=(%llu,%llu) simdutf=(%d,%llu)\n",
                ctx, len, (unsigned long long)exp_ok, (unsigned long long)exp_off, (int)s_ok, (unsigned long long)s_off);
        exit(1);
    }
#endif
    for (size_t t = 0; t < g_ntiers; ++t) {
        uint64_t got_ok = g_tiers[t].validate(buf, len);
        uint64_t got_off = g_tiers[t].validate_err(buf, len);
        if (got_ok != exp_ok || got_off != exp_off) {
            fprintf(stderr, "FAIL tier=%s (%s, len=%zu): got=(%llu,%llu) exp=(%llu,%llu)\n",
                    g_tiers[t].name, ctx, len,
                    (unsigned long long)got_ok, (unsigned long long)got_off,
                    (unsigned long long)exp_ok, (unsigned long long)exp_off);
            for (size_t k = 0; k < len && k < 64; ++k) fprintf(stderr, "%02X ", buf[k]);
            fprintf(stderr, "\n");
            exit(1);
        }
        g_total_checks += 2;
    }
}

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

static size_t emit_cp(uint8_t *dst, size_t cap, uint32_t cp) {
    if (cp < 0x80u) {
        if (cap < 1) return 0;
        dst[0] = (uint8_t)cp; return 1;
    } else if (cp < 0x800u) {
        if (cap < 2) return 0;
        dst[0] = (uint8_t)(0xC0u | (cp >> 6));
        dst[1] = (uint8_t)(0x80u | (cp & 0x3Fu));
        return 2;
    } else if (cp < 0x10000u) {
        if (cap < 3) return 0;
        dst[0] = (uint8_t)(0xE0u | (cp >> 12));
        dst[1] = (uint8_t)(0x80u | ((cp >> 6) & 0x3Fu));
        dst[2] = (uint8_t)(0x80u | (cp & 0x3Fu));
        return 3;
    } else {
        if (cap < 4) return 0;
        dst[0] = (uint8_t)(0xF0u | (cp >> 18));
        dst[1] = (uint8_t)(0x80u | ((cp >> 12) & 0x3Fu));
        dst[2] = (uint8_t)(0x80u | ((cp >> 6) & 0x3Fu));
        dst[3] = (uint8_t)(0x80u | (cp & 0x3Fu));
        return 4;
    }
}

static void fill_utf8_kind(uint8_t *buf, size_t len, int kind, uint64_t *rng) {
    size_t pos = 0;
    while (pos < len) {
        size_t rem = len - pos;
        uint64_t r = xorshift64(rng);
        uint32_t cp = 'a';
        if (kind == 0) {
            cp = (uint32_t)(r & 0x7Fu);
        } else if (kind == 1) {
            if ((r & 15u) == 0 && rem >= 2) cp = 0x00C0u + (uint32_t)((r >> 8) % 0x0180u);
            else cp = (uint32_t)(' ' + ((r >> 8) % 95u));
        } else if (kind == 2) {
            if (rem >= 3) cp = 0x4E00u + (uint32_t)(r % 0x4000u);
            else if (rem == 2) cp = 0x00E9u;
            else cp = 'x';
        } else {
            if (rem >= 4) cp = 0x1F300u + (uint32_t)(r % 0x600u);
            else if (rem == 3) cp = 0x20ACu;
            else if (rem == 2) cp = 0x00DFu;
            else cp = 'z';
        }
        pos += emit_cp(buf + pos, rem, cp);
    }
}

static void test_exhaustive_short(void) {
    uint8_t buf[4];
    /* 0-byte */
    check_buf(buf, 0, "empty");
    /* All 256 1-byte sequences */
    for (int a = 0; a < 256; ++a) {
        buf[0] = (uint8_t)a;
        check_buf(buf, 1, "1B");
    }
    /* All 65,536 2-byte sequences */
    for (int a = 0; a < 256; ++a) {
        buf[0] = (uint8_t)a;
        for (int b = 0; b < 256; ++b) {
            buf[1] = (uint8_t)b;
            check_buf(buf, 2, "2B");
        }
    }
    /* 3-byte boundary matrix: all 256 b0 x all 256 b1 x 8 key b2 = 524,288 cases */
    static const uint8_t b2_vals[] = { 0x00, 0x7F, 0x80, 0x9F, 0xA0, 0xBF, 0xC2, 0xF0 };
    for (int a = 0; a < 256; ++a) {
        buf[0] = (uint8_t)a;
        for (int b = 0; b < 256; ++b) {
            buf[1] = (uint8_t)b;
            for (size_t k = 0; k < sizeof(b2_vals); ++k) {
                buf[2] = b2_vals[k];
                check_buf(buf, 3, "3B");
            }
        }
    }
    /* 4-byte boundary matrix: 16 key b0 x all 256 b1 x 4 b2 x 4 b3 = 65,536 cases */
    static const uint8_t b0_4[] = { 0x00, 0x7F, 0x80, 0xBF, 0xC0, 0xC2, 0xDF, 0xE0, 0xED, 0xEF, 0xF0, 0xF1, 0xF3, 0xF4, 0xF5, 0xFF };
    static const uint8_t b23_4[] = { 0x00, 0x80, 0xBF, 0xC2 };
    for (size_t ia = 0; ia < sizeof(b0_4); ++ia) {
        buf[0] = b0_4[ia];
        for (int b = 0; b < 256; ++b) {
            buf[1] = (uint8_t)b;
            for (size_t ic = 0; ic < sizeof(b23_4); ++ic) {
                buf[2] = b23_4[ic];
                for (size_t id = 0; id < sizeof(b23_4); ++id) {
                    buf[3] = b23_4[id];
                    check_buf(buf, 4, "4B");
                }
            }
        }
    }
}

static void test_guard_pages_and_boundaries(void) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *map = (uint8_t *)mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (map == MAP_FAILED) { perror("mmap"); exit(2); }

    uint64_t rng = 0xDEADBEEFCAFEBABEULL;
    for (int leading = 0; leading <= 1; ++leading) {
        if (mprotect(map, 2 * page, PROT_READ | PROT_WRITE)) { perror("mprotect rw"); exit(2); }
        if (mprotect(map + (leading ? 0 : page), page, PROT_NONE)) { perror("mprotect none"); exit(2); }
        uint8_t *live = map + (leading ? page : 0);

        for (size_t len = 0; len <= 515; ++len) {
            uint8_t *p = live + (leading ? 0 : page - len);
            for (int kind = 0; kind < 4; ++kind) {
                fill_utf8_kind(p, len, kind, &rng);
                check_buf(p, len, "guard-valid");
            }
            /* Truncated sequence at exact end against PROT_NONE */
            if (len >= 1) {
                memset(p, 'A', len);
                p[len - 1] = 0xC2u; check_buf(p, len, "guard-trunc2");
                p[len - 1] = 0xE2u; check_buf(p, len, "guard-trunc3a");
                p[len - 1] = 0xF0u; check_buf(p, len, "guard-trunc4a");
                if (len >= 2) {
                    p[len - 2] = 0xE2u; p[len - 1] = 0x82u; check_buf(p, len, "guard-trunc3b");
                    p[len - 2] = 0xF0u; p[len - 1] = 0x9Fu; check_buf(p, len, "guard-trunc4b");
                }
                if (len >= 3) {
                    p[len - 3] = 0xF0u; p[len - 2] = 0x9Fu; p[len - 1] = 0x98u; check_buf(p, len, "guard-trunc4c");
                }
            }
        }
    }
    munmap(map, 2 * page);

    /* Every error position 0..515 across SIMD boundaries (16, 32, 64, 128, 256) */
    uint8_t buf[520];
    static const uint8_t bad_seqs[][4] = {
        { 0x80, 0x61, 0x61, 0x61 }, /* unexpected cont */
        { 0xC0, 0x80, 0x61, 0x61 }, /* overlong 2B */
        { 0xC1, 0xBF, 0x61, 0x61 }, /* overlong 2B */
        { 0xC2, 0x61, 0x61, 0x61 }, /* missing cont */
        { 0xE0, 0x9F, 0x80, 0x61 }, /* overlong 3B */
        { 0xED, 0xA0, 0x80, 0x61 }, /* surrogate */
        { 0xED, 0xBF, 0xBF, 0x61 }, /* surrogate */
        { 0xF0, 0x8F, 0x80, 0x80 }, /* overlong 4B */
        { 0xF4, 0x90, 0x80, 0x80 }, /* > U+10FFFF */
        { 0xF5, 0x80, 0x80, 0x80 }, /* > U+10FFFF */
        { 0xFF, 0x80, 0x80, 0x80 }, /* invalid lead */
    };
    const size_t test_lens[] = { 16, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257, 320, 515 };
    for (size_t il = 0; il < sizeof(test_lens) / sizeof(test_lens[0]); ++il) {
        size_t len = test_lens[il];
        for (size_t pos = 0; pos < len; ++pos) {
            for (size_t ib = 0; ib < sizeof(bad_seqs) / sizeof(bad_seqs[0]); ++ib) {
                /* ASCII prefix + bad seq */
                memset(buf, 'a', len);
                size_t cp = (len - pos < 4) ? (len - pos) : 4;
                memcpy(buf + pos, bad_seqs[ib], cp);
                check_buf(buf, len, "err-pos-ascii");
            }
            /* Multi-byte valid prefix right before bad byte at `pos` */
            if (pos >= 3) {
                memset(buf, 'a', len);
                buf[pos - 3] = 0xE2u; buf[pos - 2] = 0x82u; buf[pos - 1] = 0xACu;
                buf[pos] = 0x80u;
                check_buf(buf, len, "err-pos-after3B");
            }
            if (pos >= 4) {
                memset(buf, 'a', len);
                buf[pos - 4] = 0xF0u; buf[pos - 3] = 0x9Fu; buf[pos - 2] = 0x98u; buf[pos - 1] = 0x80u;
                buf[pos] = 0x80u;
                check_buf(buf, len, "err-pos-after4B");
            }
        }
    }
}

static void test_random_fuzz(void) {
    uint64_t rng = 0x123456789ABCDEF0ULL;
    uint8_t *buf = (uint8_t *)malloc(8192);
    if (!buf) exit(3);

    /* 100,000 randomized fuzz inputs across all lengths & classes */
    for (int iter = 0; iter < 100000; ++iter) {
        uint64_t r = xorshift64(&rng);
        size_t len = (iter < 50000) ? (size_t)(r % 600u) : (size_t)(r % 4096u);
        int kind = (int)((r >> 16) & 3u);
        fill_utf8_kind(buf, len, kind, &rng);
        /* 50% valid, 50% corrupted (single/double bit flip or random byte) */
        if ((iter & 1) && len > 0) {
            size_t pos = (size_t)(xorshift64(&rng) % len);
            if ((iter & 2) != 0) {
                buf[pos] ^= (uint8_t)(1u << (xorshift64(&rng) & 7u));
            } else {
                buf[pos] = (uint8_t)(xorshift64(&rng) & 0xFFu);
            }
        }
        check_buf(buf, len, "fuzz");
    }

    /* Multi-kilobyte & 1 MiB stress tests (including mixed ASCII <-> CJK transitions) */
    size_t big_n = 1024 * 1024;
    uint8_t *big = (uint8_t *)malloc(big_n);
    if (!big) exit(3);
    for (int kind = 0; kind < 4; ++kind) {
        fill_utf8_kind(big, big_n, kind, &rng);
        check_buf(big, big_n, "1MiB-valid");
        /* Inject error near start, middle, and very end */
        size_t spots[] = { 0, 31, 32, 63, 64, 255, 256, 1023, 1024, big_n / 2, big_n - 4, big_n - 1 };
        for (size_t k = 0; k < sizeof(spots) / sizeof(spots[0]); ++k) {
            uint8_t orig = big[spots[k]];
            big[spots[k]] = 0xFFu;
            check_buf(big, big_n, "1MiB-err");
            big[spots[k]] = orig;
        }
    }
    free(big);
    free(buf);
}

int main(void) {
    init_tiers();
    printf("pkg/utf8 test_utf8: hw_tier=%s active_tier=%s (%zu tiers tested",
           mw_utf8_tier_name(mw_utf8_hw_tier()),
           mw_utf8_tier_name(mw_utf8_active_tier()),
           g_ntiers);
#ifdef SIMDUTF_REF
    {
        auto sname = simdutf::get_active_implementation()->name();
        printf(", oracle=simdutf:%.*s", (int)sname.size(), sname.data());
    }
#else
    printf(", oracle=c_ref");
#endif
    printf(")\n");

    test_exhaustive_short();
    test_guard_pages_and_boundaries();
    test_random_fuzz();

    printf("PASS %llu UTF-8 checks (0 discrepancies)\n", (unsigned long long)g_total_checks);
    return 0;
}
