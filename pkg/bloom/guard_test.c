// Guard-page verification test for Mallow pkg/bloom across ALL CPU tiers (scalar, base, avx2, avx512, auto).
// Exercises all 5 RGBA f32 bloom kernels flush against both leading and trailing PROT_NONE guard pages,
// then the GPU kernels against a reference if there is a GPU, and the 16-byte alignment checks.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "include/mallow_bloom.h"
#include "vendor/bloom_pack.h"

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

/* `n` floats starting `off` floats past a 16-byte boundary. free() the base in `*base`. */
static float *alloc_at(size_t n, size_t off, void **base) {
    size_t bytes = ((n + off) * sizeof(float) + 16) & ~(size_t)15;
    float *p = aligned_alloc(16, bytes);
    if (!p) abort();
    *base = p;
    return p + off;
}

/* Pixel index with the half-sample mirror that the PSF kernels use at every edge. */
static size_t mirror(long at, long n) {
    return (size_t)(at < 0 ? -1 - at : at >= n ? 2 * n - 1 - at : at);
}

/* Weighted sum of `taps` pixels `step` apart, scaled to unit gain. */
static float ref_psf(const float *src, size_t width, long x, long y, long lim, int c, int vertical,
                     const double *weights, int taps, int first) {
    double acc = 0.0, sum = 0.0;
    for (int k = 0; k < taps; ++k) {
        size_t at = mirror((vertical ? y : x) + first + k, lim);
        size_t px = vertical ? at * width + (size_t)x : (size_t)y * width + at;
        acc += weights[k] * (double)src[px * 4 + (size_t)c];
        sum += weights[k];
    }
    return (float)(acc / sum);
}

static int check_close(const char *name, const float *got, const float *want, size_t n, float tol) {
    for (size_t i = 0; i < n; ++i) {
        if (!(fabsf(got[i] - want[i]) <= tol)) {
            fprintf(stderr, "FAIL GPU %s n=%zu i=%zu got=%g exp=%g\n", name, n, i, got[i], want[i]);
            return 1;
        }
    }
    return 0;
}

static int run_gpu_images(int has_gpu, long width, long height) {
    static const double B8[] = { 1, 8, 28, 56, 70, 56, 28, 8, 1 };
    static const double B9[] = { 1, 9, 36, 84, 126, 126, 84, 36, 9, 1 };
    size_t row = (size_t)width * 4, n = row * (size_t)height;
    float *src = malloc(n * sizeof(float)), *tmp = malloc(n * sizeof(float));
    float *dst = malloc(4 * n * sizeof(float)), *ref = malloc(4 * n * sizeof(float));
    if (!src || !tmp || !dst || !ref) return 20;
    fill_img(src, n, 7);
    uint32_t w = (uint32_t)width, h = (uint32_t)height;

    dst[0] = -7.0f;
    if (mw_bloom_psf_b8_rgba_f32_gpu_checked(dst, n - 1, src, n, w, h)
        || mw_bloom_psf_b8_rgba_f32_gpu_checked(dst, n, src, n - 1, w, h) || dst[0] != -7.0f) {
        fprintf(stderr, "FAIL GPU psf_b8 accepted a short slice\n");
        return 21;
    }
    if (mw_bloom_psf_b8_rgba_f32_gpu_checked(dst, n, src, n, w, h) != has_gpu) return 22;
    for (size_t i = 0; i < n; ++i) {
        long x = (long)(i % row / 4), y = (long)(i / row);
        tmp[i] = ref_psf(src, (size_t)width, x, y, width, (int)(i % 4), 0, B8, 9, -4);
    }
    for (size_t i = 0; i < n; ++i) {
        long x = (long)(i % row / 4), y = (long)(i / row);
        ref[i] = ref_psf(tmp, (size_t)width, x, y, height, (int)(i % 4), 1, B8, 9, -4);
    }
    if (has_gpu && check_close("psf_b8", dst, ref, n, 2e-6f)) return 23;

    size_t n_half = row * (size_t)(height / 2);
    if (mw_bloom_psf_reduce_v_b9_rgba_f32_gpu(dst, src, w, h, h / 2) != has_gpu) return 24;
    for (size_t i = 0; i < n_half; ++i) {
        long x = (long)(i % row / 4), y = (long)(i / row);
        ref[i] = ref_psf(src, (size_t)width, x, 2 * y, height, (int)(i % 4), 1, B9, 10, -4);
    }
    if (has_gpu && check_close("psf_reduce_v_b9", dst, ref, n_half, 2e-6f)) return 25;

    /* The GPU upscales the whole image, the CPU kernel one row. Neither writes the 4-pixel border. */
    fill_img(dst, 4 * n, 43);
    memcpy(ref, dst, 4 * n * sizeof(float));
    if (mw_bloom_expand_tap13_rgba_f32_gpu(dst, src, w, h, 0.4f, 0.8f) != has_gpu) return 26;
    for (size_t y = 4; y + 4 < 2 * (size_t)height; ++y) {
        mw_bloom_expand_tap13_row_f32_tier(ref + y * 2 * row, 2 * row, src, n, row, y, 0.4f, 0.8f,
                                           MW_BLOOM_TIER_SCALAR);
    }
    if (has_gpu && check_close("expand_tap13", dst, ref, 4 * n, 2e-6f)) return 27;

    free(src);
    free(tmp);
    free(dst);
    free(ref);
    return 0;
}

/* `_auto` blend with each buffer some floats past a 16-byte boundary. */
static int run_auto_blend(int has_gpu, size_t n, size_t od, size_t os) {
    void *db, *sb, *rb;
    float *dst = alloc_at(n, od, &db), *src = alloc_at(n, os, &sb), *ref = alloc_at(n, 0, &rb);
    fill_img(dst, n, 3);
    fill_img(src, n, 29);
    memcpy(ref, dst, n * sizeof(float));
    mw_bloom_blend_lerp_rgba_f32_auto(dst, n, src, n, 0.35f, 0.75f);
    int want_gpu = has_gpu && od % 4 == 0 && os % 4 == 0 && n % 4 == 0;
    if ((mw_bloom_pack_active_tier() == MW_TIER_GPU) != want_gpu) {
        fprintf(stderr, "FAIL blend_lerp n=%zu offsets=%zu,%zu ran on %s\n", n, od, os, mw_bloom_pack_tier_name());
        return 30;
    }
    mw_bloom_blend_lerp_rgba_f32_tier(ref, n, src, n, 0.35f, 0.75f, MW_BLOOM_TIER_SCALAR);
    if (check_close("blend_lerp", dst, ref, n, 1e-6f)) return 31;
    free(db);
    free(sb);
    free(rb);
    return 0;
}

static int run_gpu_suite(void) {
    int has_gpu = mw_bloom_gpu_available();
    printf("GPU probe: available=%d device=\"%s\"\n", has_gpu, mw_bloom_gpu_device_name());
    const long shapes[][2] = { { 10, 10 }, { 33, 17 }, { 128, 12 }, { 257, 40 }, { 300, 64 } };
    for (size_t i = 0; i < sizeof(shapes) / sizeof(shapes[0]); ++i) {
        int rc = run_gpu_images(has_gpu, shapes[i][0], shapes[i][1]);
        if (rc != 0) {
            fprintf(stderr, "FAIL GPU images %ldx%ld rc=%d\n", shapes[i][0], shapes[i][1], rc);
            return rc;
        }
    }
    const size_t lengths[] = { 1, 4, 7, 8, 1020, 1024, 1028, 4099, 65536 };
    for (size_t i = 0; i < sizeof(lengths) / sizeof(lengths[0]); ++i) {
        int rc = run_auto_blend(has_gpu, lengths[i], 0, 0);
        if (rc != 0) return rc;
    }
    for (size_t off = 0; off < 16; ++off) {
        int rc = run_auto_blend(has_gpu, 1024, off % 4, off / 4);
        if (rc != 0) return rc;
    }
    puts(has_gpu ? "PASS GPU image parity" : "SKIP GPU image parity (no GPU)");
    puts("PASS _auto parity with the scalar tier; requires_align16 buffers reach the GPU only when aligned");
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
    return run_gpu_suite();
}
