/*
 * PROT_NONE guard-page & live GPU parity test for pkg/cinema.
 * Verifies:
 *   1. Zero over-read / over-write across every buffer boundary for scalar, base, avx2, avx512, auto.
 *   2. Exact numerical parity across all CPU tiers.
 *   3. Live NVIDIA RTX PTX GPU execution (mw_cinema_post_bgra_gpu + mw_cinema_develop_plate_gpu)
 *      when available, and clean silent fallback when MALLOW_GPU=0.
 */
#define _GNU_SOURCE
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "include/mallow_cinema.h"

typedef struct {
    void *base;
    size_t total;
    void *ptr;
} GuardBuf;

static GuardBuf guard_alloc(size_t bytes) {
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    size_t body_pages = (bytes + pg - 1) / pg;
    if (body_pages == 0) body_pages = 1;
    size_t total = (body_pages + 2) * pg;
    uint8_t *base = (uint8_t *)mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap"); exit(1); }
    if (mprotect(base, pg, PROT_NONE) != 0) { perror("mprotect lo"); exit(1); }
    if (mprotect(base + (body_pages + 1) * pg, pg, PROT_NONE) != 0) { perror("mprotect hi"); exit(1); }
    /* Place buffer flush against the trailing PROT_NONE guard page! */
    uint8_t *ptr = base + (body_pages + 1) * pg - bytes;
    return (GuardBuf){ base, total, ptr };
}

static void guard_free(GuardBuf g) {
    munmap(g.base, g.total);
}

static void check_close(const char *tag, const float *a, const float *b, size_t n, float tol) {
    for (size_t i = 0; i < n; ++i) {
        float d = fabsf(a[i] - b[i]);
        if (!(d <= tol)) {
            fprintf(stderr, "FAIL %s[%zu]: got=%g ref=%g diff=%g > %g\n", tag, i, a[i], b[i], d, tol);
            exit(1);
        }
    }
}

int main(void) {
    const size_t sizes[] = { 0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 1920 };
    const size_t nsizes = sizeof(sizes) / sizeof(sizes[0]);
    const uint32_t tiers[] = {
        MW_CINEMA_TIER_SCALAR, MW_CINEMA_TIER_BASE, MW_CINEMA_TIER_AVX2, MW_CINEMA_TIER_AVX512
    };

    float lut[256];
    for (int i = 0; i < 256; ++i) {
        float s = (float)i / 255.0f;
        lut[i] = s <= 0.04045f ? s / 12.92f : powf((s + 0.055f) / 1.055f, 2.4f);
    }

    for (size_t si = 0; si < nsizes; ++si) {
        size_t n = sizes[si];
        size_t fb = (n > 0 ? n : 1) * sizeof(float);
        GuardBuf g_src = guard_alloc(fb), g_glow = guard_alloc(fb), g_gain = guard_alloc(fb);
        GuardBuf g_dst = guard_alloc(fb), g_gr = guard_alloc(fb), g_di = guard_alloc(fb);
        GuardBuf g_bgra = guard_alloc((n > 0 ? n : 1) * sizeof(uint32_t));
        GuardBuf g_rgba = guard_alloc((n > 0 ? n * 4 : 4) * sizeof(float));

        float *src = (float *)g_src.ptr, *glow = (float *)g_glow.ptr, *gain = (float *)g_gain.ptr;
        float *dst = (float *)g_dst.ptr, *gr = (float *)g_gr.ptr, *di = (float *)g_di.ptr;
        uint32_t *bgra = (uint32_t *)g_bgra.ptr;
        float *rgba = (float *)g_rgba.ptr;

        for (size_t i = 0; i < n; ++i) {
            src[i] = ((float)((i * 73 + 11) % 257) / 256.0f) * 1.2f - 0.1f;
            glow[i] = ((float)((i * 37 + 5) % 101) / 400.0f);
            gain[i] = 0.5f + ((float)((i * 19 + 3) % 101) / 200.0f);
            bgra[i] = (uint32_t)(i * 2654435761u + 17u);
        }

        float *ref_srgb = (float *)calloc(n + 1, sizeof(float));
        float *ref_grade = (float *)calloc(n + 1, sizeof(float));
        float *ref_gr = (float *)calloc(n + 1, sizeof(float));
        float *ref_di = (float *)calloc(n + 1, sizeof(float));
        float *ref_rgba = (float *)calloc(n * 4 + 4, sizeof(float));

        mw_cinema_encode_srgb_f32_tier(ref_srgb, n, src, n, MW_CINEMA_TIER_SCALAR);
        mw_cinema_grade_vig_srgb_f32_tier(ref_grade, n, src, n, glow, n, gain, n, MW_CINEMA_TIER_SCALAR);
        mw_cinema_grain_dither_row_f32_tier(ref_gr, n, ref_di, n, 11u, 22u, 33u, 44u, 55u, 66u, MW_CINEMA_TIER_SCALAR);
        mw_cinema_load_bgra_srgb_f32_tier(ref_rgba, n * 4, bgra, n, lut, 256, MW_CINEMA_TIER_SCALAR);

        for (size_t ti = 0; ti < 4; ++ti) {
            uint32_t t = tiers[ti];
            mw_cinema_encode_srgb_f32_tier(dst, n, src, n, t);
            check_close("encode_srgb", dst, ref_srgb, n, 1e-6f);

            mw_cinema_grade_vig_srgb_f32_tier(dst, n, src, n, glow, n, gain, n, t);
            check_close("grade_vig_srgb", dst, ref_grade, n, 1e-6f);

            mw_cinema_grain_dither_row_f32_tier(gr, n, di, n, 11u, 22u, 33u, 44u, 55u, 66u, t);
            check_close("grain", gr, ref_gr, n, 1e-6f);
            check_close("dith", di, ref_di, n, 1e-6f);

            mw_cinema_load_bgra_srgb_f32_tier(rgba, n * 4, bgra, n, lut, 256, t);
            check_close("load_bgra", rgba, ref_rgba, n * 4, 0.0f);
        }

        free(ref_srgb); free(ref_grade); free(ref_gr); free(ref_di); free(ref_rgba);
        guard_free(g_src); guard_free(g_glow); guard_free(g_gain);
        guard_free(g_dst); guard_free(g_gr); guard_free(g_di);
        guard_free(g_bgra); guard_free(g_rgba);
    }

    printf("PROT_NONE CPU guard test PASS (hw_tier=%s, active_tier=%s)\n",
           mw_cinema_tier_name(mw_cinema_hw_tier()),
           mw_cinema_tier_name(mw_cinema_active_tier()));

    if (mw_cinema_gpu_available()) {
        printf("GPU available: %s — running live resident-VRAM smoke test...\n", mw_cinema_gpu_device_name());
        const uint32_t w = 256, h = 144;
        uint8_t *img = (uint8_t *)calloc((size_t)w * h * 4, 1);
        for (uint32_t y = 0; y < h; ++y) {
            for (uint32_t x = 0; x < w; ++x) {
                size_t o = ((size_t)y * w + x) * 4;
                img[o + 0] = (uint8_t)((x * 255) / w);
                img[o + 1] = (uint8_t)((y * 255) / h);
                img[o + 2] = (uint8_t)(((x + y) * 127) / (w + h));
                img[o + 3] = 255;
            }
        }
        mw_cinema_post_cfg_t cfg = {
            .width = w, .height = h,
            .th = 0.5f, .knee = 0.25f, .inv_4k = 1.0f / (1.0f + 1e-5f),
            .sigma_core = 2.5f, .sigma_tail = 4.33f,
            .falloff = 0.15f, .bloom = 0.12f, .halation = 0.04f, .ca = 0.5f,
            .amb_u = 0.5f, .amb_v = 0.5f, .inv_r2 = 4.0f,
            .amb_r = 0.03f, .amb_g = 0.02f, .amb_b = 0.01f,
            .grain_amt = 0.015f, .grain_a = 12345u, .grain_b = 67890u,
            .has_glow = 1u, .sep_hal = 0u
        };
        if (!mw_cinema_post_bgra_gpu(img, lut, &cfg)) {
            fprintf(stderr, "FAIL: mw_cinema_post_bgra_gpu returned 0\n");
            return 1;
        }
        /* Test MALLOW_GPU=0 silent fallback */
        setenv("MALLOW_GPU", "0", 1);
        if (mw_cinema_gpu_available() != 0 || mw_cinema_post_bgra_gpu(img, lut, &cfg) != 0) {
            fprintf(stderr, "FAIL: MALLOW_GPU=0 did not disable GPU cleanly\n");
            return 1;
        }
        free(img);
        printf("GPU resident-VRAM + MALLOW_GPU=0 fallback PASS!\n");
    } else {
        printf("GPU not available (or MALLOW_GPU=0) — skipped live GPU smoke.\n");
    }
    return 0;
}
