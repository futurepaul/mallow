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
    double gbps = ((double)bytes / (double)med); // bytes/ns == GB/s (decimal 10^9)
    printf("%-38s  median=%6.3f ms   %6.2f GB/s   (result=%llu)\n",
           name, ms, gbps, (unsigned long long)checksum);
}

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

    printf("Corpus: %s (%.2f MB = %zu bytes)\n", argv[1], (double)len / (1024.0 * 1024.0), len);
    enum { WARMUP = 5, ITERS = 31 };
    uint64_t samples[ITERS];
    volatile uint64_t sink = 0;

    // 1. mw_memchr_u8 (full scan, absent byte 0x01)
    for (int i = 0; i < WARMUP; ++i) sink += mw_memchr_u8(buf, len, 0x01);
    for (int i = 0; i < ITERS; ++i) {
        uint64_t t0 = now_ns();
        uint64_t r = mw_memchr_u8(buf, len, 0x01);
        samples[i] = now_ns() - t0;
        sink = r;
    }
    report("mw_memchr_u8 (full scan, absent)", len, ITERS, samples, sink);

    // 2. mw_count_byte_u8 ('\n' line counting)
    for (int i = 0; i < WARMUP; ++i) sink += mw_count_byte_u8(buf, len, '\n');
    for (int i = 0; i < ITERS; ++i) {
        uint64_t t0 = now_ns();
        uint64_t r = mw_count_byte_u8(buf, len, '\n');
        samples[i] = now_ns() - t0;
        sink = r;
    }
    report("mw_count_byte_u8 ('\\n' lines)", len, ITERS, samples, sink);

    // 3. mw_find_literal_u8 (absent multi-byte pattern -> full scan)
    const char *pat_abs = "ZZZ_NOT_IN_CORPUS_999";
    size_t pat_abs_len = strlen(pat_abs);
    for (int i = 0; i < WARMUP; ++i)
        sink += mw_find_literal_u8(buf, len, (const uint8_t *)pat_abs, pat_abs_len);
    for (int i = 0; i < ITERS; ++i) {
        uint64_t t0 = now_ns();
        uint64_t r = mw_find_literal_u8(buf, len, (const uint8_t *)pat_abs, pat_abs_len);
        samples[i] = now_ns() - t0;
        sink = r;
    }
    report("mw_find_literal_u8 (absent 21B)", len, ITERS, samples, sink);

    // 4. mw_find_literal_u8 (1-byte fast path, absent)
    const uint8_t pat1[1] = { 0x01 };
    for (int i = 0; i < WARMUP; ++i) sink += mw_find_literal_u8(buf, len, pat1, 1);
    for (int i = 0; i < ITERS; ++i) {
        uint64_t t0 = now_ns();
        uint64_t r = mw_find_literal_u8(buf, len, pat1, 1);
        samples[i] = now_ns() - t0;
        sink = r;
    }
    report("mw_find_literal_u8 (1B fast path)", len, ITERS, samples, sink);

    // 5. mw_count_matching_lines_u8 (rare real symbol)
    const char *pat_rare = "MachCheckStatus";
    size_t pat_rare_len = strlen(pat_rare);
    for (int i = 0; i < WARMUP; ++i)
        sink += mw_count_matching_lines_u8(buf, len, (const uint8_t *)pat_rare, pat_rare_len);
    for (int i = 0; i < ITERS; ++i) {
        uint64_t t0 = now_ns();
        uint64_t r = mw_count_matching_lines_u8(buf, len, (const uint8_t *)pat_rare, pat_rare_len);
        samples[i] = now_ns() - t0;
        sink = r;
    }
    report("mw_count_matching_lines_u8 (rare)", len, ITERS, samples, sink);

    // 6. mw_count_matching_lines_u8 (medium real symbol)
    const char *pat_med = "vpmovmskb";
    size_t pat_med_len = strlen(pat_med);
    for (int i = 0; i < WARMUP; ++i)
        sink += mw_count_matching_lines_u8(buf, len, (const uint8_t *)pat_med, pat_med_len);
    for (int i = 0; i < ITERS; ++i) {
        uint64_t t0 = now_ns();
        uint64_t r = mw_count_matching_lines_u8(buf, len, (const uint8_t *)pat_med, pat_med_len);
        samples[i] = now_ns() - t0;
        sink = r;
    }
    report("mw_count_matching_lines_u8 (medium)", len, ITERS, samples, sink);

    // Reference glibc memchr & memmem for context
    for (int i = 0; i < WARMUP; ++i) sink += (memchr(buf, 0x01, len) != NULL);
    for (int i = 0; i < ITERS; ++i) {
        uint64_t t0 = now_ns();
        void *p = memchr(buf, 0x01, len);
        samples[i] = now_ns() - t0;
        sink = (p == NULL) ? len : (uint64_t)((uint8_t *)p - buf);
    }
    report("glibc memchr (reference, absent)", len, ITERS, samples, sink);

    for (int i = 0; i < WARMUP; ++i) sink += (memmem(buf, len, pat_abs, pat_abs_len) != NULL);
    for (int i = 0; i < ITERS; ++i) {
        uint64_t t0 = now_ns();
        void *p = memmem(buf, len, pat_abs, pat_abs_len);
        samples[i] = now_ns() - t0;
        sink = (p == NULL) ? len : (uint64_t)((uint8_t *)p - buf);
    }
    report("glibc memmem (reference, absent 21B)", len, ITERS, samples, sink);

    free(buf);
    return 0;
}
