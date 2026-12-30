// Guard-page verification test for Mallow pkg/bloom across ALL CPU tiers (scalar, base, avx2, avx512, auto).
// Exercises all 5 RGBA f32 bloom kernels flush against both leading and trailing PROT_NONE guard pages.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "include/mallow_bloom.h"

enum { PAGE = 4096 };

static float *alloc_guarded(int leading, size_t count, void **map_out, size_t *map_bytes_out) {
    size_t data_bytes = count * sizeof(float);
    size_t data_pages = (data_bytes + PAGE - 1) / PAGE;
    if (data_pages == 0) data_pages = 1;
    size_t total_bytes = (data_pages + 1) * PAGE;
    uint8_t *base = mmap(NULL, total_bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) return NULL;
    if (mprotect(base + (leading ? 0 : data_pages * PAGE), PAGE, PROT_NONE) != 0) {
        munmap(base, total_bytes);
        return NULL;
    }
    *map_out = base;
    *map_bytes_out = total_bytes;
    uint8_t *usable = base + (leading ? PAGE : 0);
    if (leading) return (float *)(void *)usable;
    return (float *)(void *)(usable + data_pages * PAGE - data_bytes);
}

static void fill_img(float *p, size_t n, uint32_t bias) {
    for (size_t i = 0; i < n; ++i) {
        p[i] = (float)((i * 41u + bias) % 103u) / 103.0f;
    }
}

static int run_tier_guard(uint32_t tier, int use_auto, int leading, uint64_t *calls_out) {
    uint64_t calls = 0;

    // 1. psf_h_b8_row, psf_v_b8_row, psf_reduce_v_b9_row
    const size_t widths[] = { 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65 };
    for (size_t wi = 0; wi < sizeof(widths) / sizeof(widths[0]); ++wi) {
        size_t w = widths[wi];

        // 1a. psf_h_b8_row
        size_t rf_h = (w + 8) * 4;
        void *dm = NULL, *sm = NULL; size_t db = 0, sb = 0;
        float *dst = alloc_guarded(leading, rf_h, &dm, &db);
        float *src = alloc_guarded(leading, rf_h, &sm, &sb);
        if (!dst || !src) return 1;
        fill_img(src, rf_h, 7);
        float *ref = calloc(rf_h, sizeof(float));
        mw_bloom_psf_h_b8_row_f32_tier(ref, rf_h, src, rf_h, 4, 4 + w, MW_BLOOM_TIER_SCALAR);
        memset(dst, 0, rf_h * sizeof(float));
        if (use_auto) mw_bloom_psf_h_b8_row_f32(dst, rf_h, src, rf_h, 4, 4 + w);
        else mw_bloom_psf_h_b8_row_f32_tier(dst, rf_h, src, rf_h, 4, 4 + w, tier);
        ++calls;
        for (size_t i = 0; i < rf_h; ++i) {
            if (fabsf(dst[i] - ref[i]) > 1e-6f) {
                fprintf(stderr, "FAIL psf_h_b8 tier=%u auto=%d lead=%d w=%zu i=%zu\n", tier, use_auto, leading, w, i);
                return 10;
            }
        }
        free(ref);
        munmap(dm, db);
        munmap(sm, sb);

        // 1b. psf_v_b8_row (9 rows: y=4)
        size_t rf = w * 4;
        size_t n_v = 9 * rf;
        dst = alloc_guarded(leading, rf, &dm, &db);
        src = alloc_guarded(leading, n_v, &sm, &sb);
        if (!dst || !src) return 2;
        fill_img(src, n_v, 19);
        ref = calloc(rf, sizeof(float));
        mw_bloom_psf_v_b8_row_f32_tier(ref, rf, src, n_v, rf, 4, MW_BLOOM_TIER_SCALAR);
        memset(dst, 0, rf * sizeof(float));
        if (use_auto) mw_bloom_psf_v_b8_row_f32(dst, rf, src, n_v, rf, 4);
        else mw_bloom_psf_v_b8_row_f32_tier(dst, rf, src, n_v, rf, 4, tier);
        ++calls;
        for (size_t i = 0; i < rf; ++i) {
            if (fabsf(dst[i] - ref[i]) > 1e-6f) {
                fprintf(stderr, "FAIL psf_v_b8 tier=%u auto=%d lead=%d w=%zu i=%zu\n", tier, use_auto, leading, w, i);
                return 11;
            }
        }
        free(ref);
        munmap(dm, db);
        munmap(sm, sb);

        // 1c. psf_reduce_v_b9_row (10 rows: y_out=2 -> rows 0..9)
        size_t n_r = 10 * rf;
        dst = alloc_guarded(leading, rf, &dm, &db);
        src = alloc_guarded(leading, n_r, &sm, &sb);
        if (!dst || !src) return 3;
        fill_img(src, n_r, 31);
        ref = calloc(rf, sizeof(float));
        mw_bloom_psf_reduce_v_b9_row_f32_tier(ref, rf, src, n_r, rf, 2, MW_BLOOM_TIER_SCALAR);
        memset(dst, 0, rf * sizeof(float));
        if (use_auto) mw_bloom_psf_reduce_v_b9_row_f32(dst, rf, src, n_r, rf, 2);
        else mw_bloom_psf_reduce_v_b9_row_f32_tier(dst, rf, src, n_r, rf, 2, tier);
        ++calls;
        for (size_t i = 0; i < rf; ++i) {
            if (fabsf(dst[i] - ref[i]) > 1e-6f) {
                fprintf(stderr, "FAIL psf_reduce_v_b9 tier=%u auto=%d lead=%d w=%zu i=%zu\n", tier, use_auto, leading, w, i);
                return 12;
            }
        }
        free(ref);
        munmap(dm, db);
        munmap(sm, sb);
    }

    // 2. blend_lerp_rgba across arbitrary float lengths (including non-multiple-of-4)
    const size_t blend_lens[] = {
        0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 257
    };
    for (size_t li = 0; li < sizeof(blend_lens) / sizeof(blend_lens[0]); ++li) {
        size_t n = blend_lens[li];
        void *dm = NULL, *sm = NULL; size_t db = 0, sb = 0;
        float *dst = alloc_guarded(leading, n, &dm, &db);
        float *src = alloc_guarded(leading, n, &sm, &sb);
        if (!dst || !src) return 4;
        fill_img(dst, n, 3);
        fill_img(src, n, 29);
        float *ref = malloc((n ? n : 1) * sizeof(float));
        if (n) memcpy(ref, dst, n * sizeof(float));
        mw_bloom_blend_lerp_rgba_f32_tier(ref, n, src, n, 0.35f, 0.75f, MW_BLOOM_TIER_SCALAR);
        if (use_auto) mw_bloom_blend_lerp_rgba_f32(dst, n, src, n, 0.35f, 0.75f);
        else mw_bloom_blend_lerp_rgba_f32_tier(dst, n, src, n, 0.35f, 0.75f, tier);
        ++calls;
        for (size_t i = 0; i < n; ++i) {
            if (fabsf(dst[i] - ref[i]) > 1e-6f) {
                fprintf(stderr, "FAIL blend_lerp tier=%u auto=%d lead=%d n=%zu i=%zu\n", tier, use_auto, leading, n, i);
                return 13;
            }
        }
        free(ref);
        munmap(dm, db);
        munmap(sm, sb);
    }

    // 3. expand_tap13_row across even/odd y_out and odd/multi-vector coarse widths
    const size_t coarse_ws[] = { 5, 6, 7, 8, 9, 10, 15, 16, 17, 32, 33, 65 };
    for (size_t ci = 0; ci < sizeof(coarse_ws) / sizeof(coarse_ws[0]); ++ci) {
        size_t cw = coarse_ws[ci];
        size_t rf = cw * 4;
        size_t src_len = 7 * rf;
        size_t dst_len = cw * 8;
        for (uint64_t y_out = 4; y_out <= 5; ++y_out) {
            void *dm = NULL, *sm = NULL; size_t db = 0, sb = 0;
            float *dst = alloc_guarded(leading, dst_len, &dm, &db);
            float *src = alloc_guarded(leading, src_len, &sm, &sb);
            if (!dst || !src) return 5;
            fill_img(dst, dst_len, 43);
            fill_img(src, src_len, 11);
            float *ref = malloc(dst_len * sizeof(float));
            memcpy(ref, dst, dst_len * sizeof(float));
            mw_bloom_expand_tap13_row_f32_tier(ref, dst_len, src, src_len, rf, y_out, 0.4f, 0.8f, MW_BLOOM_TIER_SCALAR);
            if (use_auto) mw_bloom_expand_tap13_row_f32(dst, dst_len, src, src_len, rf, y_out, 0.4f, 0.8f);
            else mw_bloom_expand_tap13_row_f32_tier(dst, dst_len, src, src_len, rf, y_out, 0.4f, 0.8f, tier);
            ++calls;
            for (size_t i = 0; i < dst_len; ++i) {
                if (fabsf(dst[i] - ref[i]) > 1e-5f) {
                    fprintf(stderr, "FAIL expand_tap13 tier=%u auto=%d lead=%d cw=%zu y=%llu i=%zu got=%f exp=%f\n",
                            tier, use_auto, leading, cw, (unsigned long long)y_out, i, dst[i], ref[i]);
                    return 14;
                }
            }
            free(ref);
            munmap(dm, db);
            munmap(sm, sb);
        }
    }

    *calls_out += calls;
    return 0;
}

int main(void) {
    if (sysconf(_SC_PAGESIZE) != PAGE) {
        puts("SKIP guard_test (requires 4096-byte pages)");
        return 0;
    }
    uint32_t hw = mw_bloom_hw_tier();
    printf("pkg/bloom guard_test: hw_tier=%s active_tier=%s\n",
           mw_bloom_tier_name(hw), mw_bloom_tier_name(mw_bloom_active_tier()));

    const uint32_t tiers[] = {
        MW_BLOOM_TIER_SCALAR, MW_BLOOM_TIER_BASE, MW_BLOOM_TIER_AVX2, MW_BLOOM_TIER_AVX512
    };
    uint64_t total_calls = 0;
    for (size_t ti = 0; ti < sizeof(tiers) / sizeof(tiers[0]); ++ti) {
        for (int leading = 0; leading <= 1; ++leading) {
            int rc = run_tier_guard(tiers[ti], 0, leading, &total_calls);
            if (rc != 0) return rc;
        }
    }
    for (int leading = 0; leading <= 1; ++leading) {
        int rc = run_tier_guard(0, 1, leading, &total_calls);
        if (rc != 0) return rc;
    }
    printf("PASS %llu guard-page calls across scalar/base/avx2/avx512/auto (leading & trailing PROT_NONE)\n",
           (unsigned long long)total_calls);
    return 0;
}
