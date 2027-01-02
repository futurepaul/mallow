/*
 * Head-to-head benchmark suite for Mallow pkg/base64 vs upstream simdutf.
 *
 * Build standalone (Mallow tiers only):
 *   cc -std=c11 -O3 -march=native pkg/base64/bench_base64.c \
 *      pkg/base64/vendor/api.c pkg/base64/vendor/base64_pack_dispatch.c \
 *      pkg/base64/vendor/base64_scalar.S pkg/base64/vendor/base64_avx2.S \
 *      pkg/base64/vendor/base64_avx512.S -o bench_base64
 *
 * Build head-to-head with upstream simdutf (-DSIMDUTF_REF):
 *   c++ -std=c++20 -O3 -march=native -DSIMDUTF_REF -I<simdutf-dir> \
 *      -x c++ pkg/base64/bench_base64.c -x none \
 *      api.o dispatch.o base64_*.o <simdutf-dir>/simdutf.o -o bench_base64_simdutf
 */
#define _DEFAULT_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "include/mallow_base64.h"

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

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    *s = x; return x;
}

typedef uint64_t (*b64_fn_t)(const uint8_t *, size_t, uint8_t *, size_t);

#if defined(__aarch64__) || defined(_M_ARM64)
static uint64_t wrap_arm64_scalar_enc(const uint8_t *src, size_t n, uint8_t *dst, size_t dlen) {
    return mw_base64_encode_tier(src, n, dst, dlen, MW_BASE64_TIER_SCALAR);
}
static uint64_t wrap_arm64_scalar_dec(const uint8_t *src, size_t n, uint8_t *dst, size_t dlen) {
    return mw_base64_decode_tier(src, n, dst, dlen, MW_BASE64_TIER_SCALAR);
}
#endif

#ifdef SIMDUTF_REF
static uint64_t wrap_simdutf_encode(const uint8_t *src, size_t n, uint8_t *dst, size_t dlen) {
    (void)dlen;
    return (uint64_t)simdutf::binary_to_base64((const char *)src, n, (char *)dst);
}

static uint64_t wrap_simdutf_decode(const uint8_t *src, size_t n, uint8_t *dst, size_t dlen) {
    size_t out = dlen;
    simdutf::result r = simdutf::base64_to_binary_safe(
        (const char *)src, n, (char *)dst, out,
        simdutf::base64_default, simdutf::last_chunk_handling_options::strict);
    return (r.error == simdutf::SUCCESS) ? (uint64_t)out : MW_BASE64_ERR;
}
#endif

static double measure_gbps(b64_fn_t fn, const uint8_t *src, size_t n,
                           uint8_t *dst, size_t dlen, size_t inner_reps, uint64_t expected_ret) {
    enum { WARMUP = 4, SAMPLES = 15 };
    uint64_t times[SAMPLES];
    volatile uint64_t sink = 0;

    for (int w = 0; w < WARMUP; ++w) {
        uint64_t acc = 0;
        for (size_t r = 0; r < inner_reps; ++r) {
            const uint8_t *volatile ps = src;
            uint8_t *volatile pd = dst;
            acc += fn(ps, n, pd, dlen);
        }
        sink ^= acc ^ dst[0];
    }
    for (int s = 0; s < SAMPLES; ++s) {
        uint64_t t0 = now_ns();
        uint64_t acc = 0;
        for (size_t r = 0; r < inner_reps; ++r) {
            const uint8_t *volatile ps = src;
            uint8_t *volatile pd = dst;
            acc += fn(ps, n, pd, dlen);
        }
        uint64_t dt = now_ns() - t0;
        times[s] = dt;
        if (acc != expected_ret * (uint64_t)inner_reps) {
            fprintf(stderr, "ERROR: benchmark return mismatch (got=%llu exp=%llu)\n",
                    (unsigned long long)acc, (unsigned long long)(expected_ret * inner_reps));
            exit(1);
        }
        sink ^= acc ^ dst[0];
    }
    (void)sink;
    qsort(times, SAMPLES, sizeof(uint64_t), cmp_u64);
    uint64_t med = times[SAMPLES / 2];
    double total_input_bytes = (double)n * (double)inner_reps;
    return total_input_bytes / (double)med; /* input bytes / ns == decimal input GB/s */
}

static size_t reps_for_size(size_t len) {
    if (len <= 64u) return 100000u;
    if (len <= 4096u) return 4096u;
    return 32u;
}

static const char *size_label(size_t len) {
    if (len == 64u) return "64 B";
    if (len == 4096u) return "4 KB";
    if (len == 1048576u) return "1 MB";
    return "?";
}

int main(void) {
    printf("=== Mallow pkg/base64 Head-to-Head Benchmark (median of 15 samples, decimal input GB/s) ===\n");
    printf("Mallow hw_tier=%s active_tier=%s",
           mw_base64_tier_name(mw_base64_hw_tier()),
           mw_base64_tier_name(mw_base64_active_tier()));
#ifdef SIMDUTF_REF
    {
        auto sname = simdutf::get_active_implementation()->name();
        printf(" | simdutf=%.*s", (int)sname.size(), sname.data());
    }
#endif
    printf("\n\n");

    const size_t sizes[] = { 64u, 4096u, 1048576u };
    const size_t max_n = 1048576u;
    const size_t max_enc = ((max_n + 2u) / 3u) * 4u + 64u;

    uint8_t *raw = (uint8_t *)alloc_aligned64(max_n + 64u);
    uint8_t *enc = (uint8_t *)alloc_aligned64(max_enc);
    uint8_t *dec = (uint8_t *)alloc_aligned64(max_n + 64u);

    uint64_t rng = 0x9E3779B97F4A7C15ULL;
    for (size_t i = 0; i < max_n; ++i) raw[i] = (uint8_t)(xorshift64(&rng) & 0xFFu);

#if defined(__x86_64__) || defined(_M_X64)
    printf("%-16s %-6s | %9s %9s %9s", "Operation", "InSize", "scalar", "avx2", "avx512");
#ifdef SIMDUTF_REF
    printf(" | %9s | %8s", "simdutf", "ratio");
#endif
    printf("\n");
    printf("------------------------------------------------------------------------\n");
#elif defined(__aarch64__) || defined(_M_ARM64)
    printf("%-16s %-6s | %10s %10s", "Operation", "InSize", "c_scalar", "arm64_neon");
#ifdef SIMDUTF_REF
    printf(" | %9s | %8s", "simdutf", "ratio");
#endif
    printf("\n");
    printf("------------------------------------------------------------------------\n");
#endif

    /* Encode: input size = 64 B, 4 KB, 1 MB raw binary */
    for (size_t si = 0; si < sizeof(sizes) / sizeof(sizes[0]); ++si) {
        size_t n = sizes[si];
        size_t exp_out = ((n + 2u) / 3u) * 4u;
        size_t reps = reps_for_size(n);
#if defined(__x86_64__) || defined(_M_X64)
        double g_sc = measure_gbps(mw_base64_encode_scalar, raw, n, enc, max_enc, reps, exp_out);
        double g_a2 = measure_gbps(mw_base64_encode_avx2, raw, n, enc, max_enc, reps, exp_out);
        double g_a5 = measure_gbps(mw_base64_encode_avx512, raw, n, enc, max_enc, reps, exp_out);
        printf("%-16s %-6s | %8.2f  %8.2f  %8.2f ", "Base64 Encode", size_label(n), g_sc, g_a2, g_a5);
#ifdef SIMDUTF_REF
        double g_su = measure_gbps(wrap_simdutf_encode, raw, n, enc, max_enc, reps, exp_out);
        printf("| %8.2f  | %7.2fx", g_su, g_a5 / g_su);
#endif
        printf("\n");
#elif defined(__aarch64__) || defined(_M_ARM64)
        double g_sc = measure_gbps(wrap_arm64_scalar_enc, raw, n, enc, max_enc, reps, exp_out);
        double g_ne = measure_gbps(mw_base64_encode_arm64, raw, n, enc, max_enc, reps, exp_out);
        printf("%-16s %-6s | %9.2f  %9.2f ", "Base64 Encode", size_label(n), g_sc, g_ne);
#ifdef SIMDUTF_REF
        double g_su = measure_gbps(wrap_simdutf_encode, raw, n, enc, max_enc, reps, exp_out);
        printf("| %8.2f  | %7.2fx", g_su, g_ne / g_su);
#endif
        printf("\n");
#endif
    }
    printf("\n");

    /* Decode: input size = 64 B, 4 KB, 1 MB valid Base64 text (all multiples of 4) */
    for (size_t si = 0; si < sizeof(sizes) / sizeof(sizes[0]); ++si) {
        size_t b64_n = sizes[si];
        size_t raw_n = (b64_n / 4u) * 3u;
        size_t elen = (size_t)mw_base64_encode(raw, raw_n, enc, max_enc);
        if (elen != b64_n) { fprintf(stderr, "encode setup error\n"); exit(1); }
        size_t reps = reps_for_size(b64_n);
#if defined(__x86_64__) || defined(_M_X64)
        double g_sc = measure_gbps(mw_base64_decode_scalar, enc, b64_n, dec, max_n + 64u, reps, raw_n);
        double g_a2 = measure_gbps(mw_base64_decode_avx2, enc, b64_n, dec, max_n + 64u, reps, raw_n);
        double g_a5 = measure_gbps(mw_base64_decode_avx512, enc, b64_n, dec, max_n + 64u, reps, raw_n);
        printf("%-16s %-6s | %8.2f  %8.2f  %8.2f ", "Base64 Decode", size_label(b64_n), g_sc, g_a2, g_a5);
#ifdef SIMDUTF_REF
        double g_su = measure_gbps(wrap_simdutf_decode, enc, b64_n, dec, max_n + 64u, reps, raw_n);
        printf("| %8.2f  | %7.2fx", g_su, g_a5 / g_su);
#endif
        printf("\n");
#elif defined(__aarch64__) || defined(_M_ARM64)
        double g_sc = measure_gbps(wrap_arm64_scalar_dec, enc, b64_n, dec, max_n + 64u, reps, raw_n);
        double g_ne = measure_gbps(mw_base64_decode_arm64, enc, b64_n, dec, max_n + 64u, reps, raw_n);
        printf("%-16s %-6s | %9.2f  %9.2f ", "Base64 Decode", size_label(b64_n), g_sc, g_ne);
#ifdef SIMDUTF_REF
        double g_su = measure_gbps(wrap_simdutf_decode, enc, b64_n, dec, max_n + 64u, reps, raw_n);
        printf("| %8.2f  | %7.2fx", g_su, g_ne / g_su);
#endif
        printf("\n");
#endif
    }

    free(raw); free(enc); free(dec);
    return 0;
}
