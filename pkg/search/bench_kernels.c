#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "include/mallow_search.h"

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static void report(const char *name, size_t bytes, int iters, uint64_t *samples_ns, uint64_t checksum) {
    qsort(samples_ns, (size_t)iters, sizeof(uint64_t), cmp_u64);
    uint64_t med = samples_ns[iters / 2];
    double ms = (double)med / 1e6;
    double gbps = ((double)bytes / (double)med); /* bytes/ns == GB/s (decimal 10^9) */
    printf("%-46s  median=%7.3f ms   %7.2f GB/s   (result=%llu)\n",
           name, ms, gbps, (unsigned long long)checksum);
}

#define RUN_BENCH(label, expr, warmup, iters) do { \
    uint64_t samples[31]; \
    volatile uint64_t sink = 0; \
    for (int _i = 0; _i < (warmup); ++_i) sink += (expr); \
    for (int _i = 0; _i < (iters); ++_i) { \
        uint64_t _t0 = now_ns(); \
        uint64_t _r = (expr); \
        samples[_i] = now_ns() - _t0; \
        sink = _r; \
    } \
    report(label, len, (iters), samples, sink); \
} while (0)

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s <corpus_file>\n", argv[0]);
        return 2;
    }
    FILE *f = fopen(argv[1], "rb");
    if (!f) { perror("fopen"); return 1; }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    size_t len = (size_t)sz;
    uint8_t *buf = aligned_alloc(64, ((len + 63) / 64) * 64);
    if (!buf || fread(buf, 1, len, f) != len) { perror("read"); return 1; }
    fclose(f);

    printf("Corpus: %s (%.2f MiB = %zu bytes)\n", argv[1], (double)len / (1024.0 * 1024.0), len);
    printf("CPU HW tier: %s | GPU available: %d (%s)\n\n",
           mw_search_tier_name(mw_search_hw_cpu_tier()),
           mw_search_gpu_available(),
           mw_search_gpu_device_name());

    char pat_abs[32];
    snprintf(pat_abs, sizeof(pat_abs), "%s_%d_%s", "QQQ_ABSENT", 98765, "MALLOW");
    size_t pat_abs_len = strlen(pat_abs);
    const char *pat_rare = "MachCheckStatus";
    size_t pat_rare_len = strlen(pat_rare);
    const char *pat_med = "vpmovmskb";
    size_t pat_med_len = strlen(pat_med);

    /* CPU tiers: AVX-512, AVX2, Base */
    const uint32_t tiers[] = { MW_SEARCH_TIER_AVX512, MW_SEARCH_TIER_AVX2, MW_SEARCH_TIER_BASE };
    for (size_t ti = 0; ti < 3; ++ti) {
        uint32_t t = tiers[ti];
        const char *tn = mw_search_tier_name(t);
        char label[64];

        snprintf(label, sizeof(label), "[%s] mw_memchr_u8 (absent)", tn);
        RUN_BENCH(label, mw_memchr_u8_tier(buf, len, 0x01, t), 5, 21);

        snprintf(label, sizeof(label), "[%s] mw_count_byte_u8 ('\\n')", tn);
        RUN_BENCH(label, mw_count_byte_u8_tier(buf, len, '\n', t), 5, 21);

        snprintf(label, sizeof(label), "[%s] mw_find_literal_u8 (absent 21B)", tn);
        RUN_BENCH(label, mw_find_literal_u8_tier(buf, len, (const uint8_t *)pat_abs, pat_abs_len, t), 5, 21);

        snprintf(label, sizeof(label), "[%s] mw_count_matching_lines (rare)", tn);
        RUN_BENCH(label, mw_count_matching_lines_u8_tier(buf, len, (const uint8_t *)pat_rare, pat_rare_len, t), 5, 21);

        snprintf(label, sizeof(label), "[%s] mw_count_matching_lines (medium)", tn);
        RUN_BENCH(label, mw_count_matching_lines_u8_tier(buf, len, (const uint8_t *)pat_med, pat_med_len, t), 5, 21);
        printf("\n");
    }

    /* GPU Tier: Both End-to-End (H2D + kernel + D2H) AND Resident VRAM (multi-query) */
    if (mw_search_gpu_available()) {
        RUN_BENCH("[gpu e2e] mw_memchr_u8 (absent)", mw_memchr_u8_gpu(buf, len, 0x01), 3, 15);
        RUN_BENCH("[gpu e2e] mw_count_byte_u8 ('\\n')", mw_count_byte_u8_gpu(buf, len, '\n'), 3, 15);
        RUN_BENCH("[gpu e2e] mw_find_literal_u8 (absent 21B)",
                  mw_find_literal_u8_gpu(buf, len, (const uint8_t *)pat_abs, pat_abs_len), 3, 15);
        RUN_BENCH("[gpu e2e] mw_count_matching_lines (rare)",
                  mw_count_matching_lines_u8_gpu(buf, len, (const uint8_t *)pat_rare, pat_rare_len), 3, 15);
        printf("\n");

        mw_gpu_haystack_t *gh = mw_gpu_haystack_create(buf, len);
        if (gh) {
            RUN_BENCH("[gpu vram] mw_memchr_u8 (absent)", mw_gpu_haystack_memchr(gh, 0x01), 5, 21);
            RUN_BENCH("[gpu vram] mw_count_byte_u8 ('\\n')", mw_gpu_haystack_count_byte(gh, '\n'), 5, 21);
            RUN_BENCH("[gpu vram] mw_find_literal_u8 (absent 21B)",
                      mw_gpu_haystack_find_literal(gh, (const uint8_t *)pat_abs, pat_abs_len), 5, 21);
            RUN_BENCH("[gpu vram] mw_count_matching_lines (rare)",
                      mw_gpu_haystack_count_matching_lines(gh, (const uint8_t *)pat_rare, pat_rare_len), 5, 21);
            RUN_BENCH("[gpu vram] mw_count_matching_lines (medium)",
                      mw_gpu_haystack_count_matching_lines(gh, (const uint8_t *)pat_med, pat_med_len), 5, 21);
            mw_gpu_haystack_destroy(gh);
            printf("\n");
        }
    }

    /* Reference glibc memchr & memmem */
    RUN_BENCH("[glibc] memchr (absent)", (memchr(buf, 0x01, len) == NULL ? (uint64_t)len : 0ull), 5, 21);
    RUN_BENCH("[glibc] memmem (absent 21B)",
              (memmem(buf, len, pat_abs, pat_abs_len) == NULL ? (uint64_t)len : 0ull), 5, 21);

    free(buf);
    return 0;
}
