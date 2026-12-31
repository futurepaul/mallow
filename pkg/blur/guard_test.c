// Guard-page verification test for Mallow pkg/blur across ALL CPU tiers (scalar, base, avx2, avx512, auto).
// Exercises all 4 RGBA f32 blur kernels flush against both leading and trailing PROT_NONE guard pages,
// then the whole-image GPU blur against a reference, if there is a GPU.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "include/mallow_blur.h"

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

static void fill_img(float *p, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        p[i] = (float)((i * 53u + 17u) % 101u) / 101.0f;
    }
}

static void fill_weights(float *w, size_t r) {
    float sum = 0.0f;
    for (size_t j = 0; j <= r; ++j) {
        float v = 1.0f / (1.0f + (float)(j * j) * 0.25f);
        w[j] = v;
        sum += (j == 0) ? v : 2.0f * v;
    }
    for (size_t j = 0; j <= r; ++j) w[j] /= sum;
}

static int run_tier_guard(uint32_t tier, int use_auto, int leading, uint64_t *calls_out) {
    const size_t widths[] = { 0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 97 };
    const size_t radii[]  = { 0, 1, 4, 12 };
    uint64_t calls = 0;

    // 1. Horizontal exact + FMA
    for (size_t ri = 0; ri < sizeof(radii) / sizeof(radii[0]); ++ri) {
        size_t r = radii[ri];
        void *wm = NULL; size_t wb = 0;
        float *w = alloc_guarded(leading, r + 1, &wm, &wb);
        if (!w) return 1;
        fill_weights(w, r);

        for (size_t wi = 0; wi < sizeof(widths) / sizeof(widths[0]); ++wi) {
            size_t mid_px = widths[wi];
            size_t row_px = mid_px + 2 * r;
            size_t n = row_px * 4;
            void *dm = NULL, *sm = NULL; size_t db = 0, sb = 0;
            float *dst = alloc_guarded(leading, n, &dm, &db);
            float *src = alloc_guarded(leading, n, &sm, &sb);
            if (!dst || !src) return 2;
            fill_img(src, n);

            // Reference scalar
            float *ref = calloc(n ? n : 1, sizeof(float));
            mw_blur_h_mid_rgba_f32_tier(ref, n, src, n, w, r + 1, r, r + mid_px, r, MW_BLUR_TIER_SCALAR);

            memset(dst, 0, n * sizeof(float));
            if (use_auto) mw_blur_h_mid_rgba_f32(dst, n, src, n, w, r + 1, r, r + mid_px, r);
            else mw_blur_h_mid_rgba_f32_tier(dst, n, src, n, w, r + 1, r, r + mid_px, r, tier);
            ++calls;
            for (size_t i = 0; i < n; ++i) {
                uint32_t gb = 0, rb = 0;
                memcpy(&gb, &dst[i], 4);
                memcpy(&rb, &ref[i], 4);
                if (gb != rb) {
                    fprintf(stderr, "FAIL blur_h exact tier=%u auto=%d lead=%d mid=%zu r=%zu i=%zu\n",
                            tier, use_auto, leading, mid_px, r, i);
                    return 10;
                }
            }

            memset(dst, 0, n * sizeof(float));
            if (use_auto) mw_blur_h_mid_rgba_f32_fma(dst, n, src, n, w, r + 1, r, r + mid_px, r);
            else mw_blur_h_mid_rgba_f32_fma_tier(dst, n, src, n, w, r + 1, r, r + mid_px, r, tier);
            ++calls;
            for (size_t i = 0; i < n; ++i) {
                if (fabsf(dst[i] - ref[i]) > 1e-6f) {
                    fprintf(stderr, "FAIL blur_h fma tier=%u auto=%d lead=%d mid=%zu r=%zu i=%zu\n",
                            tier, use_auto, leading, mid_px, r, i);
                    return 11;
                }
            }

            free(ref);
            munmap(dm, db);
            munmap(sm, sb);
        }
        munmap(wm, wb);
    }

    // 2. Vertical exact + FMA
    const size_t v_widths[] = { 1, 2, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33, 65 };
    const size_t v_radii[]  = { 0, 1, 4 };
    for (size_t ri = 0; ri < sizeof(v_radii) / sizeof(v_radii[0]); ++ri) {
        size_t r = v_radii[ri];
        size_t h = 2 * r + 3;
        size_t y = r + 1;
        void *wm = NULL; size_t wb = 0;
        float *w = alloc_guarded(leading, r + 1, &wm, &wb);
        if (!w) return 3;
        fill_weights(w, r);

        for (size_t wi = 0; wi < sizeof(v_widths) / sizeof(v_widths[0]); ++wi) {
            size_t px_w = v_widths[wi];
            size_t rf = px_w * 4;
            size_t n = h * rf;
            void *dm = NULL, *sm = NULL; size_t db = 0, sb = 0;
            float *dst = alloc_guarded(leading, n, &dm, &db);
            float *src = alloc_guarded(leading, n, &sm, &sb);
            if (!dst || !src) return 4;
            fill_img(src, n);

            float *ref = calloc(n, sizeof(float));
            mw_blur_v_mid_rgba_f32_tier(ref, n, src, n, w, r + 1, rf, y, 0, px_w, r, MW_BLUR_TIER_SCALAR);

            memset(dst, 0, n * sizeof(float));
            if (use_auto) mw_blur_v_mid_rgba_f32(dst, n, src, n, w, r + 1, rf, y, 0, px_w, r);
            else mw_blur_v_mid_rgba_f32_tier(dst, n, src, n, w, r + 1, rf, y, 0, px_w, r, tier);
            ++calls;
            for (size_t i = 0; i < n; ++i) {
                uint32_t gb = 0, rb = 0;
                memcpy(&gb, &dst[i], 4);
                memcpy(&rb, &ref[i], 4);
                if (gb != rb) {
                    fprintf(stderr, "FAIL blur_v exact tier=%u auto=%d lead=%d w=%zu r=%zu i=%zu\n",
                            tier, use_auto, leading, px_w, r, i);
                    return 12;
                }
            }

            memset(dst, 0, n * sizeof(float));
            if (use_auto) mw_blur_v_mid_rgba_f32_fma(dst, n, src, n, w, r + 1, rf, y, 0, px_w, r);
            else mw_blur_v_mid_rgba_f32_fma_tier(dst, n, src, n, w, r + 1, rf, y, 0, px_w, r, tier);
            ++calls;
            for (size_t i = 0; i < n; ++i) {
                if (fabsf(dst[i] - ref[i]) > 1e-6f) {
                    fprintf(stderr, "FAIL blur_v fma tier=%u auto=%d lead=%d w=%zu r=%zu i=%zu\n",
                            tier, use_auto, leading, px_w, r, i);
                    return 13;
                }
            }

            free(ref);
            munmap(dm, db);
            munmap(sm, sb);
        }
        munmap(wm, wb);
    }

    *calls_out += calls;
    return 0;
}

/* Direct double-precision separable blur along one axis, as the GPU kernels define it. */
static void ref_blur_axis(float *dst, const float *src, const float *w, int width, int height,
                          int radius, int clamp, int vertical) {
    int lim = vertical ? height : width;
    for (int y = 0; y < height; ++y) {
        for (int x = 0; x < width; ++x) {
            for (int c = 0; c < 4; ++c) {
                double acc = 0.0;
                for (int j = -radius; j <= radius; ++j) {
                    int at = (vertical ? y : x) + j;
                    if (at < 0 || at >= lim) {
                        if (!clamp) continue;
                        at = at < 0 ? 0 : lim - 1;
                    }
                    int px = vertical ? at * width + x : y * width + at;
                    acc += (double)w[abs(j)] * (double)src[px * 4 + c];
                }
                dst[(y * width + x) * 4 + c] = (float)acc;
            }
        }
    }
}

static int run_gpu_suite(void) {
    int has_gpu = mw_blur_gpu_available();
    printf("GPU probe: available=%d device=\"%s\"\n", has_gpu, mw_blur_gpu_device_name());
    const int shapes[][3] = { { 1, 1, 0 }, { 1, 9, 4 }, { 7, 5, 12 }, { 255, 3, 1 }, { 256, 8, 4 }, { 301, 37, 12 } };
    for (size_t i = 0; i < 2 * sizeof(shapes) / sizeof(shapes[0]); ++i) {
        int width = shapes[i / 2][0], height = shapes[i / 2][1], radius = shapes[i / 2][2], clamp = (int)(i % 2);
        size_t n = (size_t)width * (size_t)height * 4;
        float weights[13];
        fill_weights(weights, (size_t)radius);
        float *src = malloc(n * sizeof(float)), *dst = malloc(n * sizeof(float));
        float *tmp = malloc(n * sizeof(float)), *ref = malloc(n * sizeof(float));
        if (!src || !dst || !tmp || !ref) return 20;
        fill_img(src, n);
        ref_blur_axis(tmp, src, weights, width, height, radius, clamp, 0);
        ref_blur_axis(ref, tmp, weights, width, height, radius, clamp, 1);

        /* A slice that is one float short must be refused, and the output left alone. */
        dst[0] = -7.0f;
        uint32_t w = (uint32_t)width, h = (uint32_t)height, r = (uint32_t)radius, cl = (uint32_t)clamp;
        if (mw_blur_rgba_f32_gpu_checked(dst, n - 1, src, n, weights, r + 1, w, h, r, cl)
            || mw_blur_rgba_f32_gpu_checked(dst, n, src, n - 1, weights, r + 1, w, h, r, cl)
            || mw_blur_rgba_f32_gpu_checked(dst, n, src, n, weights, r, w, h, r, cl) || dst[0] != -7.0f) {
            fprintf(stderr, "FAIL GPU blur accepted a short slice\n");
            return 21;
        }
        int ran = mw_blur_rgba_f32_gpu_checked(dst, n, src, n, weights, r + 1, w, h, r, cl);
        if (ran != has_gpu) {
            fprintf(stderr, "FAIL GPU blur returned %d with available=%d\n", ran, has_gpu);
            return 22;
        }
        for (size_t k = 0; ran && k < n; ++k) {
            if (!(fabsf(dst[k] - ref[k]) <= 2e-6f)) {
                fprintf(stderr, "FAIL GPU blur %dx%d r=%d clamp=%d i=%zu got=%g exp=%g\n",
                        width, height, radius, clamp, k, dst[k], ref[k]);
                return 23;
            }
        }
        free(src);
        free(dst);
        free(tmp);
        free(ref);
    }
    puts(has_gpu ? "PASS GPU blur parity, clamped and zero edges" : "SKIP GPU blur parity (no GPU)");
    return 0;
}

int main(void) {
    if (sysconf(_SC_PAGESIZE) != PAGE) {
        puts("SKIP guard_test (requires 4096-byte pages)");
        return 0;
    }
    uint32_t hw = mw_blur_hw_tier();
    printf("pkg/blur guard_test: hw_tier=%s active_tier=%s\n",
           mw_blur_tier_name(hw), mw_blur_tier_name(mw_blur_active_tier()));

    const uint32_t tiers[] = {
        MW_BLUR_TIER_SCALAR, MW_BLUR_TIER_BASE, MW_BLUR_TIER_AVX2, MW_BLUR_TIER_AVX512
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
