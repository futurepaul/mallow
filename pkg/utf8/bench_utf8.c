/*
 * Head-to-head benchmark suite for Mallow pkg/utf8 vs upstream simdutf.
 *
 * Build standalone (Mallow tiers only):
 *   cc -std=c11 -O3 -march=native pkg/utf8/bench_utf8.c \
 *      pkg/utf8/vendor/api.c pkg/utf8/vendor/utf8_pack_dispatch.c \
 *      pkg/utf8/vendor/utf8_scalar.S pkg/utf8/vendor/utf8_avx2.S \
 *      pkg/utf8/vendor/utf8_avx512.S -o bench_utf8
 *
 * Build head-to-head with upstream simdutf (-DSIMDUTF_REF):
 *   c++ -std=c++20 -O3 -march=native -DSIMDUTF_REF -I<simdutf-dir> \
 *      -x c++ pkg/utf8/bench_utf8.c -x none \
 *      api.o dispatch.o utf8_*.o <simdutf-dir>/simdutf.o -o bench_utf8_simdutf
 */
#define _DEFAULT_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "include/mallow_utf8.h"

#ifdef SIMDUTF_REF
#include "simdutf.h"
#endif

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a;
    uint64_t y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static void *alloc_aligned64(size_t n) {
    size_t padded = ((n + 63u) / 64u) * 64u;
    if (padded == 0) padded = 64;
    void *p = NULL;
    if (posix_memalign(&p, 64, padded) != 0) {
        perror("posix_memalign");
        exit(1);
    }
    return p;
}

/* Fill buffer with repeating valid UTF-8 chunks, truncating cleanly at UTF-8 boundaries
   and padding any final 1..3 bytes with ASCII space so exact length is preserved and valid. */
static void fill_utf8_pattern(uint8_t *dst, size_t len, const char *pattern) {
    size_t plen = strlen(pattern);
    size_t pos = 0;
    while (pos < len) {
        size_t i = 0;
        while (i < plen && pos < len) {
            uint8_t b = (uint8_t)pattern[i];
            size_t clen = 1;
            if ((b & 0xE0u) == 0xC0u) clen = 2;
            else if ((b & 0xF0u) == 0xE0u) clen = 3;
            else if ((b & 0xF8u) == 0xF0u) clen = 4;
            if (i + clen > plen) break;
            if (pos + clen <= len) {
                memcpy(dst + pos, pattern + i, clen);
                pos += clen;
                i += clen;
            } else {
                while (pos < len) dst[pos++] = (uint8_t)' ';
                return;
            }
        }
    }
}

/* Dense CJK/Emoji: pad final 1..2 bytes with a 2-byte non-ASCII char or keep exact 3/4-byte boundary. */
static void fill_dense_cjk_emoji(uint8_t *dst, size_t len) {
    /* 3-byte CJK + 4-byte Emoji (100% non-ASCII, zero ASCII bypass!) */
    static const uint8_t chunk[] =
        "\xE6\x97\xA5\xE6\x9C\xAC\xE8\xAA\x9E\xE3\x83\x86\xE3\x82\xB9\xE3\x83\x88"
        "\xF0\x9F\x9A\x80\xF0\x9F\x94\xA5\xE6\xBC\xA2\xE5\xAD\x97\xE6\xA4\x9C\xE8\xA8\xBC"
        "\xF0\x9F\x8E\x89\xE2\x9C\xA8\xE4\xB8\xAD\xE6\x96\x87\xE5\xAD\x97\xE7\xAC\xA6"
        "\xED\x95\x9C\xEA\xB8\x80\xF0\x9F\xA6\x80\xF0\x9F\x92\xA1";
    size_t clen_tot = sizeof(chunk) - 1;
    size_t pos = 0;
    while (pos + 4u <= len) {
        size_t i = 0;
        while (i < clen_tot && pos + 4u <= len) {
            uint8_t b = chunk[i];
            size_t clen = ((b & 0xF8u) == 0xF0u) ? 4u : 3u;
            if (pos + clen > len) break;
            memcpy(dst + pos, chunk + i, clen);
            pos += clen;
            i += clen;
        }
    }
    size_t rem = len - pos;
    if (rem == 3u) {
        dst[pos] = 0xE6u; dst[pos + 1] = 0x97u; dst[pos + 2] = 0xA5u;
    } else if (rem == 2u) {
        dst[pos] = 0xC3u; dst[pos + 1] = 0xA9u;
    } else if (rem == 1u) {
        dst[pos] = 0x20u;
    }
}

typedef uint64_t (*val_fn_t)(const uint8_t *, size_t);

#if defined(__aarch64__) || defined(_M_ARM64)
static uint64_t wrap_arm64_neon(const uint8_t *s, size_t n) {
    uint8_t scratch[16];
    return mw_utf8_validate_neon(s, n, scratch, sizeof(scratch));
}
#endif

#ifdef SIMDUTF_REF
static uint64_t wrap_simdutf(const uint8_t *s, size_t n) {
    return simdutf::validate_utf8((const char *)s, n) ? 1ull : 0ull;
}
#endif

static double measure_gbps(val_fn_t fn, const uint8_t *buf, size_t len, size_t inner_reps) {
    enum { WARMUP = 4, SAMPLES = 15 };
    uint64_t times[SAMPLES];
    volatile uint64_t sink = 0;

    for (int w = 0; w < WARMUP; ++w) {
        uint64_t acc = 0;
        for (size_t r = 0; r < inner_reps; ++r) {
            const uint8_t *volatile p = buf;
            acc += fn(p, len);
        }
        sink ^= acc;
    }
    for (int s = 0; s < SAMPLES; ++s) {
        uint64_t t0 = now_ns();
        uint64_t acc = 0;
        for (size_t r = 0; r < inner_reps; ++r) {
            const uint8_t *volatile p = buf;
            acc += fn(p, len);
        }
        uint64_t dt = now_ns() - t0;
        times[s] = dt;
        if (acc != (uint64_t)inner_reps) {
            fprintf(stderr, "ERROR: benchmark validation failed (acc=%llu != %zu)\n",
                    (unsigned long long)acc, inner_reps);
            exit(1);
        }
        sink ^= acc;
    }
    (void)sink;
    qsort(times, SAMPLES, sizeof(uint64_t), cmp_u64);
    uint64_t med = times[SAMPLES / 2];
    double total_bytes = (double)len * (double)inner_reps;
    return total_bytes / (double)med; /* bytes / ns == decimal GB/s */
}

static size_t reps_for_size(size_t len) {
    if (len <= 64u) return 100000u;
    if (len <= 4096u) return 4096u;
    if (len <= 1048576u) return 32u;
    return 4u;
}

static const char *size_label(size_t len) {
    if (len == 64u) return "64 B";
    if (len == 4096u) return "4 KB";
    if (len == 1048576u) return "1 MB";
    if (len == 16777216u) return "16 MB";
    return "?";
}

int main(void) {
    printf("=== Mallow pkg/utf8 Head-to-Head Benchmark (median of 15 samples, decimal GB/s) ===\n");
    printf("Mallow hw_tier=%s active_tier=%s",
           mw_utf8_tier_name(mw_utf8_hw_tier()),
           mw_utf8_tier_name(mw_utf8_active_tier()));
#ifdef SIMDUTF_REF
    {
        auto sname = simdutf::get_active_implementation()->name();
        printf(" | simdutf=%.*s", (int)sname.size(), sname.data());
    }
#endif
    printf("\n\n");

    static const char *ASCII_PAT =
        "<article class=\"post\" data-id=\"4096\">"
        "function validateUtf8(input) { return input.length > 0 && input[0] < 128; }"
        "const config = { host: \"api.example.com\", port: 8443, tls: true };\n"
        "</article>\n";

    /* ~95% ASCII + ~5% 2-byte accented Latin (French/German/Spanish/Nordic prose). */
    static const char *WESTERN_PAT =
        "The caf\xC3\xA9 in M\xC3\xBCnchen served cr\xC3\xA8me br\xC3\xBBl\xC3\xA9"
        "e while senior engineers reviewed Espa\xC3\xB1ol specifications and "
        "K\xC3\xB8" "benhavn protocols for high-throughput networking systems, "
        "measuring latency across servers in Z\xC3\xBCrich, Montr\xC3\xA9"
        "al, S\xC3\xA3o Paulo, and Malm\xC3\xB6 with strict RFC 3629 UTF-8 "
        "compliance and zero-allocation streaming parsers in production.\n";

    const size_t sizes[] = { 64u, 4096u, 1048576u, 16777216u };
    const char *ds_names[] = { "Pure ASCII", "Western European (~95% ASCII)", "Dense CJK/Emoji (0% ASCII)" };

    uint8_t *buf = (uint8_t *)alloc_aligned64(16777216u);

#if defined(__x86_64__) || defined(_M_X64)
    printf("%-30s %-6s | %9s %9s %9s", "Dataset", "Size", "scalar", "avx2", "avx512");
#ifdef SIMDUTF_REF
    printf(" | %9s | %8s", "simdutf", "ratio");
#endif
    printf("\n");
    printf("--------------------------------------------------------------------------------\n");
#elif defined(__aarch64__) || defined(_M_ARM64)
    printf("%-30s %-6s | %10s %10s", "Dataset", "Size", "arm64_swar", "arm64_neon");
#ifdef SIMDUTF_REF
    printf(" | %9s | %8s", "simdutf", "ratio");
#endif
    printf("\n");
    printf("--------------------------------------------------------------------------------\n");
#endif

    for (int ds = 0; ds < 3; ++ds) {
        for (size_t si = 0; si < sizeof(sizes) / sizeof(sizes[0]); ++si) {
            size_t len = sizes[si];
            if (ds == 0) fill_utf8_pattern(buf, len, ASCII_PAT);
            else if (ds == 1) fill_utf8_pattern(buf, len, WESTERN_PAT);
            else fill_dense_cjk_emoji(buf, len);

            size_t reps = reps_for_size(len);
#if defined(__x86_64__) || defined(_M_X64)
            double g_sc = measure_gbps(mw_utf8_validate_scalar, buf, len, reps);
            double g_a2 = measure_gbps(mw_utf8_validate_avx2, buf, len, reps);
            double g_a5 = measure_gbps(mw_utf8_validate_avx512, buf, len, reps);
            printf("%-30s %-6s | %8.2f  %8.2f  %8.2f ",
                   ds_names[ds], size_label(len), g_sc, g_a2, g_a5);
#ifdef SIMDUTF_REF
            double g_su = measure_gbps(wrap_simdutf, buf, len, reps);
            printf("| %8.2f  | %7.2fx", g_su, g_a5 / g_su);
#endif
            printf("\n");
#elif defined(__aarch64__) || defined(_M_ARM64)
            double g_sw = measure_gbps(mw_utf8_validate_arm64, buf, len, reps);
            double g_ne = measure_gbps(wrap_arm64_neon, buf, len, reps);
            printf("%-30s %-6s | %9.2f  %9.2f ",
                   ds_names[ds], size_label(len), g_sw, g_ne);
#ifdef SIMDUTF_REF
            double g_su = measure_gbps(wrap_simdutf, buf, len, reps);
            printf("| %8.2f  | %7.2fx", g_su, g_ne / g_su);
#endif
            printf("\n");
#endif
        }
        printf("\n");
    }

    free(buf);
    return 0;
}
