/*
 * Exhaustive differential & guard-page test suite for Mallow pkg/base64.
 *
 * Build standalone (against C reference):
 *   cc -std=c11 -O2 -Wall -Wextra -Werror test_base64.c vendor/api.c vendor/base64_pack_dispatch.c vendor/base64_*.S -o test_base64
 *
 * Build with upstream simdutf differential oracle (-DSIMDUTF_REF):
 *   c++ -std=c++20 -O3 -march=native -DSIMDUTF_REF -I<simdutf-dir> -x c++ test_base64.c -x none ... <simdutf-dir>/simdutf.o -o test_base64_simdutf
 */
#define _DEFAULT_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "include/mallow_base64.h"

#ifdef SIMDUTF_REF
#include "simdutf.h"
#endif

static const char REF_ENC[65] =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

static uint8_t ref_dec_val(uint8_t c) {
    if (c >= 'A' && c <= 'Z') return (uint8_t)(c - 'A');
    if (c >= 'a' && c <= 'z') return (uint8_t)(c - 'a' + 26u);
    if (c >= '0' && c <= '9') return (uint8_t)(c - '0' + 52u);
    if (c == '+') return 62u;
    if (c == '/') return 63u;
    return 255u;
}

static uint64_t ref_encode(const uint8_t *src, size_t n, uint8_t *dst, size_t dlen) {
    if (n == 0) return 0;
    size_t out_len = ((n + 2u) / 3u) * 4u;
    if (out_len > dlen) return 0;
    size_t i = 0, o = 0;
    while (i + 3u <= n) {
        uint32_t b0 = src[i], b1 = src[i + 1], b2 = src[i + 2];
        dst[o] = REF_ENC[b0 >> 2];
        dst[o + 1] = REF_ENC[((b0 & 3u) << 4) | (b1 >> 4)];
        dst[o + 2] = REF_ENC[((b1 & 15u) << 2) | (b2 >> 6)];
        dst[o + 3] = REF_ENC[b2 & 63u];
        i += 3; o += 4;
    }
    if (n - i == 1u) {
        uint32_t b0 = src[i];
        dst[o] = REF_ENC[b0 >> 2];
        dst[o + 1] = REF_ENC[(b0 & 3u) << 4];
        dst[o + 2] = '='; dst[o + 3] = '=';
    } else if (n - i == 2u) {
        uint32_t b0 = src[i], b1 = src[i + 1];
        dst[o] = REF_ENC[b0 >> 2];
        dst[o + 1] = REF_ENC[((b0 & 3u) << 4) | (b1 >> 4)];
        dst[o + 2] = REF_ENC[(b1 & 15u) << 2];
        dst[o + 3] = '=';
    }
    return (uint64_t)out_len;
}

static uint64_t ref_decode(const uint8_t *src, size_t n, uint8_t *dst, size_t dlen) {
    if (n == 0) return 0;
    if ((n & 3u) != 0) return MW_BASE64_ERR;
    size_t pad = 0;
    if (src[n - 1] == '=') { pad = 1; if (src[n - 2] == '=') pad = 2; }
    size_t out_len = (n >> 2) * 3u - pad;
    if (out_len > dlen) return MW_BASE64_ERR;
    size_t full_end = pad ? (n - 4u) : n;
    size_t i = 0, o = 0;
    while (i < full_end) {
        uint8_t v0 = ref_dec_val(src[i]), v1 = ref_dec_val(src[i + 1]);
        uint8_t v2 = ref_dec_val(src[i + 2]), v3 = ref_dec_val(src[i + 3]);
        if ((v0 | v1 | v2 | v3) & 0xC0u) return MW_BASE64_ERR;
        dst[o] = (uint8_t)((v0 << 2) | (v1 >> 4));
        dst[o + 1] = (uint8_t)(((v1 & 15u) << 4) | (v2 >> 2));
        dst[o + 2] = (uint8_t)(((v2 & 3u) << 6) | v3);
        i += 4; o += 3;
    }
    if (pad == 1u) {
        uint8_t v0 = ref_dec_val(src[i]), v1 = ref_dec_val(src[i + 1]), v2 = ref_dec_val(src[i + 2]);
        if (((v0 | v1 | v2) & 0xC0u) || (v2 & 3u)) return MW_BASE64_ERR;
        dst[o] = (uint8_t)((v0 << 2) | (v1 >> 4));
        dst[o + 1] = (uint8_t)(((v1 & 15u) << 4) | (v2 >> 2));
    } else if (pad == 2u) {
        uint8_t v0 = ref_dec_val(src[i]), v1 = ref_dec_val(src[i + 1]);
        if (((v0 | v1) & 0xC0u) || (v1 & 15u)) return MW_BASE64_ERR;
        dst[o] = (uint8_t)((v0 << 2) | (v1 >> 4));
    }
    return (uint64_t)out_len;
}

typedef uint64_t (*b64_fn_t)(const uint8_t *, size_t, uint8_t *, size_t);

typedef struct {
    const char *name;
    b64_fn_t encode;
    b64_fn_t decode;
} tier_entry_t;

static tier_entry_t g_tiers[6];
static size_t g_ntiers = 0;
static uint64_t g_total_checks = 0;

static void init_tiers(void) {
    g_ntiers = 0;
#if defined(__x86_64__) || defined(_M_X64)
    uint32_t hw = mw_base64_hw_tier();
    g_tiers[g_ntiers++] = (tier_entry_t){ "scalar", mw_base64_encode_scalar, mw_base64_decode_scalar };
    if (hw >= MW_BASE64_TIER_AVX2) {
        g_tiers[g_ntiers++] = (tier_entry_t){ "avx2", mw_base64_encode_avx2, mw_base64_decode_avx2 };
    }
    if (hw >= MW_BASE64_TIER_AVX512) {
        g_tiers[g_ntiers++] = (tier_entry_t){ "avx512", mw_base64_encode_avx512, mw_base64_decode_avx512 };
    }
#elif defined(__aarch64__) || defined(_M_ARM64)
    g_tiers[g_ntiers++] = (tier_entry_t){ "arm64_neon", mw_base64_encode_arm64, mw_base64_decode_arm64 };
#endif
    g_tiers[g_ntiers++] = (tier_entry_t){ "auto", mw_base64_encode, mw_base64_decode };
}

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    *s = x; return x;
}

static void check_roundtrip(const uint8_t *raw, size_t len, uint8_t *enc_ref, uint8_t *enc_got,
                            uint8_t *dec_got, size_t enc_cap, size_t dec_cap, const char *ctx) {
    (void)dec_cap;
    uint64_t exp_enc_len = ref_encode(raw, len, enc_ref, enc_cap);
#ifdef SIMDUTF_REF
    size_t s_enc_len = simdutf::binary_to_base64((const char *)raw, len, (char *)enc_got);
    if ((uint64_t)s_enc_len != exp_enc_len || (exp_enc_len > 0 && memcmp(enc_got, enc_ref, (size_t)exp_enc_len) != 0)) {
        fprintf(stderr, "REF vs SIMDUTF ENCODE MISMATCH (%s, len=%zu)\n", ctx, len);
        exit(1);
    }
    size_t s_dec_len = dec_cap;
    simdutf::result s_dec = simdutf::base64_to_binary_safe(
        (const char *)enc_ref, (size_t)exp_enc_len, (char *)dec_got, s_dec_len,
        simdutf::base64_default, simdutf::last_chunk_handling_options::strict);
    if (s_dec.error != simdutf::SUCCESS || s_dec_len != len || (len > 0 && memcmp(dec_got, raw, len) != 0)) {
        fprintf(stderr, "REF vs SIMDUTF DECODE MISMATCH (%s, len=%zu)\n", ctx, len);
        exit(1);
    }
#endif
    for (size_t t = 0; t < g_ntiers; ++t) {
        memset(enc_got, 0xCC, (size_t)exp_enc_len + 16);
        uint64_t got_el = g_tiers[t].encode(raw, len, enc_got, (size_t)exp_enc_len);
        if (got_el != exp_enc_len || (exp_enc_len > 0 && memcmp(enc_got, enc_ref, (size_t)exp_enc_len) != 0)) {
            fprintf(stderr, "FAIL encode tier=%s (%s, len=%zu): got_len=%llu exp_len=%llu\n",
                    g_tiers[t].name, ctx, len, (unsigned long long)got_el, (unsigned long long)exp_enc_len);
            exit(1);
        }
        /* Check sentinel past output untouched */
        if (enc_got[(size_t)exp_enc_len] != 0xCCu) {
            fprintf(stderr, "FAIL encode overwrite tier=%s (%s, len=%zu)\n", g_tiers[t].name, ctx, len);
            exit(1);
        }

        memset(dec_got, 0xDD, len + 16);
        uint64_t got_dl = g_tiers[t].decode(enc_ref, (size_t)exp_enc_len, dec_got, len);
        if (got_dl != (uint64_t)len || (len > 0 && memcmp(dec_got, raw, len) != 0)) {
            fprintf(stderr, "FAIL decode tier=%s (%s, len=%zu): got_len=%llu exp_len=%zu\n",
                    g_tiers[t].name, ctx, len, (unsigned long long)got_dl, len);
            exit(1);
        }
        if (dec_got[len] != 0xDDu) {
            fprintf(stderr, "FAIL decode overwrite tier=%s (%s, len=%zu)\n", g_tiers[t].name, ctx, len);
            exit(1);
        }
        g_total_checks += 2;
    }
}

static void check_decode_raw(const uint8_t *b64, size_t n, uint8_t *out_ref, uint8_t *out_got,
                             size_t cap, int compare_simdutf, const char *ctx) {
    uint64_t exp = ref_decode(b64, n, out_ref, cap);
#ifdef SIMDUTF_REF
    if (compare_simdutf) {
        size_t s_out = cap;
        simdutf::result sr = simdutf::base64_to_binary_safe(
            (const char *)b64, n, (char *)out_got, s_out,
            simdutf::base64_default, simdutf::last_chunk_handling_options::strict);
        uint64_t s_exp = (sr.error == simdutf::SUCCESS) ? (uint64_t)s_out : MW_BASE64_ERR;
        if (s_exp != exp || (exp != MW_BASE64_ERR && exp > 0 && memcmp(out_got, out_ref, (size_t)exp) != 0)) {
            fprintf(stderr, "REF vs SIMDUTF DECODE-RAW MISMATCH (%s, n=%zu): ref=%llu simdutf=%llu (err=%d)\n",
                    ctx, n, (unsigned long long)exp, (unsigned long long)s_exp, (int)sr.error);
            exit(1);
        }
    }
#else
    (void)compare_simdutf;
#endif
    for (size_t t = 0; t < g_ntiers; ++t) {
        uint64_t got = g_tiers[t].decode(b64, n, out_got, cap);
        if (got != exp || (exp != MW_BASE64_ERR && exp > 0 && memcmp(out_got, out_ref, (size_t)exp) != 0)) {
            fprintf(stderr, "FAIL decode-raw tier=%s (%s, n=%zu): got=%llu exp=%llu\n",
                    g_tiers[t].name, ctx, n, (unsigned long long)got, (unsigned long long)exp);
            exit(1);
        }
        g_total_checks += 1;
    }
}

static void test_guard_pages(void) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *smap = (uint8_t *)mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *dmap = (uint8_t *)mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *rmap = (uint8_t *)mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (smap == MAP_FAILED || dmap == MAP_FAILED || rmap == MAP_FAILED) { perror("mmap"); exit(2); }

    uint8_t enc_ref[1024];
    uint64_t rng = 0xCAFEBABE13572468ULL;

    for (int leading = 0; leading <= 1; ++leading) {
        mprotect(smap, 2 * page, PROT_READ | PROT_WRITE);
        mprotect(dmap, 2 * page, PROT_READ | PROT_WRITE);
        mprotect(rmap, 2 * page, PROT_READ | PROT_WRITE);
        mprotect(smap + (leading ? 0 : page), page, PROT_NONE);
        mprotect(dmap + (leading ? 0 : page), page, PROT_NONE);
        mprotect(rmap + (leading ? 0 : page), page, PROT_NONE);
        uint8_t *slive = smap + (leading ? page : 0);
        uint8_t *dlive = dmap + (leading ? page : 0);
        uint8_t *rlive = rmap + (leading ? page : 0);

        for (size_t len = 0; len <= 515; ++len) {
            size_t elen = (len == 0) ? 0 : ((len + 2u) / 3u) * 4u;
            uint8_t *src = slive + (leading ? 0 : page - len);
            uint8_t *enc = dlive + (leading ? 0 : page - elen);
            uint8_t *dec = rlive + (leading ? 0 : page - len);
            for (size_t i = 0; i < len; ++i) src[i] = (uint8_t)(xorshift64(&rng) & 0xFFu);
            ref_encode(src, len, enc_ref, sizeof(enc_ref));

            for (size_t t = 0; t < g_ntiers; ++t) {
                uint64_t got_el = g_tiers[t].encode(src, len, enc, elen);
                if (got_el != (uint64_t)elen || (elen > 0 && memcmp(enc, enc_ref, elen) != 0)) {
                    fprintf(stderr, "FAIL guard encode tier=%s leading=%d len=%zu\n", g_tiers[t].name, leading, len);
                    exit(1);
                }
                uint64_t got_dl = g_tiers[t].decode(enc, elen, dec, len);
                if (got_dl != (uint64_t)len || (len > 0 && memcmp(dec, src, len) != 0)) {
                    fprintf(stderr, "FAIL guard decode tier=%s leading=%d len=%zu\n", g_tiers[t].name, leading, len);
                    exit(1);
                }
                /* Undersized dst check */
                if (elen > 0) {
                    uint8_t *short_enc = dlive + (leading ? 0 : page - (elen - 1));
                    if (g_tiers[t].encode(src, len, short_enc, elen - 1) != 0) {
                        fprintf(stderr, "FAIL guard short-enc tier=%s len=%zu\n", g_tiers[t].name, len);
                        exit(1);
                    }
                }
                if (len > 0) {
                    uint8_t *short_dec = rlive + (leading ? 0 : page - (len - 1));
                    if (g_tiers[t].decode(enc, elen, short_dec, len - 1) != MW_BASE64_ERR) {
                        fprintf(stderr, "FAIL guard short-dec tier=%s len=%zu\n", g_tiers[t].name, len);
                        exit(1);
                    }
                }
                g_total_checks += 4;
            }
        }
    }
    munmap(smap, 2 * page);
    munmap(dmap, 2 * page);
    munmap(rmap, 2 * page);
}

static void test_exhaustive_byte_injections(void) {
    /* Valid 64-byte Base64 (decodes to 48 bytes), inject ALL 256 byte values at EVERY position 0..63! */
    uint8_t raw[96];
    uint8_t base_b64[128], test_b64[128], out_ref[128], out_got[128];
    uint64_t rng = 0x5555AAAA12349876ULL;
    for (size_t i = 0; i < 96; ++i) raw[i] = (uint8_t)(xorshift64(&rng) & 0xFFu);

    const size_t raw_lens[] = { 48, 47, 46, 72, 96 };
    for (size_t il = 0; il < sizeof(raw_lens) / sizeof(raw_lens[0]); ++il) {
        size_t rlen = raw_lens[il];
        size_t blen = (size_t)ref_encode(raw, rlen, base_b64, sizeof(base_b64));
        size_t pos_lim = (blen < 64) ? blen : 64;
        for (size_t pos = 0; pos < pos_lim; ++pos) {
            for (int b = 0; b < 256; ++b) {
                memcpy(test_b64, base_b64, blen);
                test_b64[pos] = (uint8_t)b;
                /* Note: replacing 1 char in a 4k-length Base64 string with whitespace leaves 4k-1 chars,
                 * which simdutf::strict ALSO rejects (BASE64_INPUT_REMAINDER)!
                 * Exception: if the original string already ended with '=' padding, replacing a '=' with
                 * whitespace could leave 2 or 3 chars + 0 or 1 '=' — still rejected by strict!
                 * Only exception: replacing '=' at blen-1 with whitespace? No, 4k-2 chars + 1 '=' is 4k-1 (rejected!).
                 * Wait: replacing '=' at blen-2 of '==' with whitespace leaves 4k-2 + '=' = 4k-1 (rejected!).
                 * Replacing '=' at blen-1 of '=' with whitespace leaves 4k-1 (rejected!).
                 * So ALL 256 byte values at EVERY position 0..63 have 100% parity with simdutf::strict! */
                check_decode_raw(test_b64, blen, out_ref, out_got, sizeof(out_got), 1, "inject256");
            }
        }
        /* Also test tail positions of 96->128 buffer */
        if (blen > 64) {
            for (size_t pos = blen - 8; pos < blen; ++pos) {
                for (int b = 0; b < 256; ++b) {
                    memcpy(test_b64, base_b64, blen);
                    test_b64[pos] = (uint8_t)b;
                    check_decode_raw(test_b64, blen, out_ref, out_got, sizeof(out_got), 1, "inject256-tail");
                }
            }
        }
    }

    /* Bad lengths (not multiple of 4) and padding edge cases */
    for (size_t bad_n = 1; bad_n <= 67; ++bad_n) {
        if ((bad_n & 3u) == 0) continue;
        memset(test_b64, 'A', bad_n);
        check_decode_raw(test_b64, bad_n, out_ref, out_got, sizeof(out_got), 1, "bad-len");
    }
    /* Explicit non-canonical trailing bits & bad padding quartets */
    static const char *edge_cases[] = {
        "AA==", "AB==", "AP==", "AQ==", "////", "AAA=", "AAB=", "AAC=", "AAD=",
        "====", "A===", "=AAA", "A=AA", "AA=A", "AA=B", "A==A", "AAAA====",
        "    ", "AA  ", "AAAA    "
    };
    for (size_t k = 0; k < sizeof(edge_cases) / sizeof(edge_cases[0]); ++k) {
        size_t len = strlen(edge_cases[k]);
        /* Note: whitespace-only "    " or "AAAA    " is ignored by WHATWG simdutf, rejected by strict RFC 4648 */
        int has_space = (strchr(edge_cases[k], ' ') != NULL);
        check_decode_raw((const uint8_t *)edge_cases[k], len, out_ref, out_got, sizeof(out_got), !has_space, "edge");
    }
}

static void test_roundtrips_and_1mb(void) {
    uint64_t rng = 0x9988776655443322ULL;
    size_t max_raw = 1024 * 1024;
    size_t max_enc = ((max_raw + 2u) / 3u) * 4u + 64u;
    uint8_t *raw = (uint8_t *)malloc(max_raw + 64);
    uint8_t *enc_ref = (uint8_t *)malloc(max_enc);
    uint8_t *enc_got = (uint8_t *)malloc(max_enc);
    uint8_t *dec_got = (uint8_t *)malloc(max_raw + 64);
    if (!raw || !enc_ref || !enc_got || !dec_got) exit(3);

    /* All lengths 0..515 round-trip */
    for (size_t len = 0; len <= 515; ++len) {
        for (size_t i = 0; i < len; ++i) raw[i] = (uint8_t)(xorshift64(&rng) & 0xFFu);
        check_roundtrip(raw, len, enc_ref, enc_got, dec_got, max_enc, max_raw + 64, "len0..515");
    }

    /* Random sizes up to 1 MiB */
    const size_t sizes[] = { 516, 1000, 1024, 4095, 4096, 4097, 16384, 65535, 65536, 262144, 1024 * 1024 };
    for (size_t is = 0; is < sizeof(sizes) / sizeof(sizes[0]); ++is) {
        size_t len = sizes[is];
        for (size_t i = 0; i < len; ++i) raw[i] = (uint8_t)(xorshift64(&rng) & 0xFFu);
        check_roundtrip(raw, len, enc_ref, enc_got, dec_got, max_enc, max_raw + 64, "large");

        /* Single invalid char injected at start, middle, and end of 1 MiB Base64 */
        size_t elen = (size_t)ref_encode(raw, len, enc_ref, max_enc);
        size_t spots[] = { 0, 15, 31, 47, 63, 64, elen / 2, elen - 5, elen - 1 };
        for (size_t k = 0; k < sizeof(spots) / sizeof(spots[0]); ++k) {
            if (spots[k] >= elen) continue;
            uint8_t orig = enc_ref[spots[k]];
            enc_ref[spots[k]] = '@';
            check_decode_raw(enc_ref, elen, raw, dec_got, max_raw + 64, 1, "large-corrupt");
            enc_ref[spots[k]] = orig;
        }
    }

    free(raw); free(enc_ref); free(enc_got); free(dec_got);
}

int main(void) {
    init_tiers();
    printf("pkg/base64 test_base64: hw_tier=%s active_tier=%s (%zu tiers tested",
           mw_base64_tier_name(mw_base64_hw_tier()),
           mw_base64_tier_name(mw_base64_active_tier()),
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

    test_guard_pages();
    test_exhaustive_byte_injections();
    test_roundtrips_and_1mb();

    printf("PASS %llu Base64 checks (0 discrepancies)\n", (unsigned long long)g_total_checks);
    return 0;
}
