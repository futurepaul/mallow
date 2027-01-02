/*
 * PROT_NONE guard-page & live GPU parity test for pkg/cinema.
 * Verifies:
 *   1. Zero over-read / over-write across every buffer boundary for scalar, base, avx2, avx512, auto.
 *   2. Bit-exact Mallow tiers, with a tolerance for the separate C fallback.
 *   3. If there is a GPU: mw_cinema_post_bgra_gpu within one code of the CPU kernels, the neutral
 *      axis of mw_cinema_develop_plate_gpu, and that glow only adds light.
 *   4. MALLOW_GPU=0 turns the GPU off, and short slices are refused.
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
        if (tol == 0 ? memcmp(&a[i], &b[i], sizeof(float)) != 0 : !(d <= tol)) {
            fprintf(stderr, "FAIL %s[%zu]: got=%a ref=%a diff=%g tolerance=%g\n", tag, i, a[i], b[i], d, tol);
            exit(1);
        }
    }
}

static uint32_t hash32(uint32_t h) {
    h = (h ^ (h >> 16)) * 2146121005u;
    h = (h ^ (h >> 15)) * 2221713035u;
    return h ^ (h >> 16);
}

static float clamp01(float x) {
    return x < 0.0f ? 0.0f : x > 1.0f ? 1.0f : x;
}

static uint32_t *make_bgra(uint32_t w, uint32_t h) {
    uint32_t *img = malloc((size_t)w * h * sizeof(uint32_t));
    if (!img) { perror("malloc"); exit(1); }
    for (uint32_t y = 0; y < h; ++y) {
        for (uint32_t x = 0; x < w; ++x) {
            img[(size_t)y * w + x] = ((x ^ y) & 255u) << 24 | (x * 255u / w) << 16 | (y * 255u / h) << 8
                                     | (x * 7u + y * 13u) % 256u;
        }
    }
    return img;
}

/* What the GPU pass does without glow, aberration, ambient light or grain, from the CPU kernels. */
static void ref_post(uint32_t *bgra, uint32_t w, uint32_t h, const float *lut, float falloff) {
    size_t row = (size_t)w * 4;
    float *lin = malloc(row * sizeof(float)), *glow = calloc(row, sizeof(float)), *gain = malloc(row * sizeof(float));
    float *enc = malloc(row * sizeof(float)), *grain = malloc(w * sizeof(float)), *dith = malloc(w * sizeof(float));
    if (!lin || !glow || !gain || !enc || !grain || !dith) { perror("malloc"); exit(1); }
    float aspect = (float)w / (float)h, r2_scale = 4.0f / (aspect * aspect + 1.0f);
    for (uint32_t y = 0; y < h; ++y) {
        uint32_t *line = bgra + (size_t)y * w;
        mw_cinema_load_bgra_srgb_f32(lin, row, line, w, lut, 256);
        for (size_t i = 0; i < row; ++i) {
            float dx = (((float)(i / 4) + 0.5f) / (float)w - 0.5f) * aspect, dy = ((float)y + 0.5f) / (float)h - 0.5f;
            float v = 1.0f / (1.0f + falloff * (dx * dx + dy * dy) * r2_scale);
            gain[i] = v * v;
        }
        mw_cinema_grade_vig_srgb_f32(enc, row, lin, row, glow, row, gain, row);
        mw_cinema_grain_dither_row_f32(grain, w, dith, w, 0, 0, 0, 0, hash32(y + 1374496523u), hash32(y + 3039394381u));
        for (uint32_t x = 0; x < w; ++x) {
            uint32_t out = line[x] & 0xFF000000u;
            for (int c = 0; c < 3; ++c) {
                float e = enc[x * 4u + (uint32_t)c], edge = clamp01(255.0f * fminf(e, 1.0f - e));
                out |= (uint32_t)(255.0f * clamp01(e + dith[x] * edge) + 0.5f) << (16 - 8 * c);
            }
            line[x] = out;
        }
    }
    free(lin); free(glow); free(gain); free(enc); free(grain); free(dith);
}

static void check_post_gpu(uint32_t w, uint32_t h, const float *lut) {
    size_t n = (size_t)w * h;
    mw_cinema_post_cfg_t cfg = {
        .width = w, .height = h, .th = 0.5f, .knee = 0.25f, .inv_4k = 1.0f / (1.0f + 1e-5f),
        .sigma_core = 2.5f, .sigma_tail = 4.33f, .falloff = 0.15f, .amb_u = 0.5f, .amb_v = 0.5f, .inv_r2 = 4.0f
    };
    uint32_t words[sizeof(cfg) / 4];
    memcpy(words, &cfg, sizeof(cfg));
    uint32_t *got = make_bgra(w, h), *ref = make_bgra(w, h), *lit = make_bgra(w, h);

    if (mw_cinema_post_bgra_gpu_checked(got, n - 1, lut, 256, words, 25)
        || mw_cinema_post_bgra_gpu_checked(got, n, lut, 255, words, 25)
        || mw_cinema_post_bgra_gpu_checked(got, n, lut, 256, words, 24) || memcmp(got, ref, n * 4) != 0) {
        fprintf(stderr, "FAIL post_bgra accepted a short slice\n");
        exit(1);
    }
    if (!mw_cinema_post_bgra_gpu_checked(got, n, lut, 256, words, 25)) {
        fprintf(stderr, "FAIL post_bgra did not run on the GPU\n");
        exit(1);
    }
    cfg.has_glow = 1;
    cfg.bloom = 0.12f;
    cfg.halation = 0.04f;
    if (!mw_cinema_post_bgra_gpu((uint8_t *)lit, lut, &cfg)) {
        fprintf(stderr, "FAIL post_bgra with glow did not run on the GPU\n");
        exit(1);
    }
    ref_post(ref, w, h, lut, cfg.falloff);
    uint64_t added = 0;
    for (size_t i = 0; i < n; ++i) {
        for (int c = 0; c < 32; c += 8) {
            int g = (int)(got[i] >> c & 255u), e = (int)(ref[i] >> c & 255u), l = (int)(lit[i] >> c & 255u);
            if (abs(g - e) > (c == 24 ? 0 : 1) || (c == 24 ? l != e : l < g - 1)) {
                fprintf(stderr, "FAIL post_bgra %ux%u pixel %zu bit %d: gpu=%d cpu=%d with glow=%d\n", w, h, i, c, g, e, l);
                exit(1);
            }
            if (l > g) added += (uint64_t)(l - g);
        }
    }
    if (added == 0) {
        fprintf(stderr, "FAIL post_bgra glow added no light\n");
        exit(1);
    }
    free(got); free(ref); free(lit);
}

/* AgX keeps greys grey, never darkens a brighter input, and maps 0.18 to 0.18. */
static void check_develop_gpu(uint32_t w, uint32_t h) {
    size_t n = (size_t)w * h * 4;
    float *src = malloc(n * sizeof(float)), *dst = malloc(n * sizeof(float));
    if (!src || !dst) { perror("malloc"); exit(1); }
    for (size_t i = 0; i < n; ++i) src[i] = 0.18f * exp2f((float)(i / 4 % w) / (float)(w - 1) * 16.0f - 8.0f);
    for (size_t y = 0; y < h; ++y) {
        for (size_t c = 0; c < 4; ++c) src[(y * w + w / 2) * 4 + c] = 0.18f;
    }
    mw_cinema_develop_cfg_t cfg = { .width = w, .height = h, .contrast = 1.0f, .amb_u = 0.5f, .amb_v = 0.5f, .inv_r2 = 4.0f };
    uint32_t words[sizeof(cfg) / 4];
    memcpy(words, &cfg, sizeof(cfg));
    dst[0] = -7.0f;
    if (mw_cinema_develop_plate_gpu_checked(dst, n - 1, src, n, words, 22)
        || mw_cinema_develop_plate_gpu_checked(dst, n, src, n - 1, words, 22)
        || mw_cinema_develop_plate_gpu_checked(dst, n, src, n, words, 21) || dst[0] != -7.0f) {
        fprintf(stderr, "FAIL develop_plate accepted a short slice\n");
        exit(1);
    }
    if (!mw_cinema_develop_plate_gpu_checked(dst, n, src, n, words, 22)) {
        fprintf(stderr, "FAIL develop_plate did not run on the GPU\n");
        exit(1);
    }
    for (size_t i = 0; i < n; i += 4) {
        const float *p = dst + i;
        size_t x = i / 4 % w;
        int ok = p[0] >= 0.0f && p[0] <= 1.0f && p[3] == 1.0f;
        ok = ok && fabsf(p[0] - p[1]) <= 2e-3f && fabsf(p[0] - p[2]) <= 2e-3f;
        ok = ok && (x == 0 || p[0] >= p[-4] - 1e-5f);
        ok = ok && (x != w / 2 || fabsf(p[0] - 0.18f) <= 1e-3f);
        if (!ok) {
            fprintf(stderr, "FAIL develop_plate pixel %zu: grey %g became %g %g %g %g\n", i / 4, src[i], p[0], p[1], p[2], p[3]);
            exit(1);
        }
    }
    free(src); free(dst);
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

        mw_cinema_encode_srgb_f32_tier(ref_srgb, n, src, n, MW_CINEMA_TIER_BASE);
        mw_cinema_grade_vig_srgb_f32_tier(ref_grade, n, src, n, glow, n, gain, n, MW_CINEMA_TIER_BASE);
        mw_cinema_grain_dither_row_f32_tier(ref_gr, n, ref_di, n, 11u, 22u, 33u, 44u, 55u, 66u, MW_CINEMA_TIER_BASE);
        mw_cinema_load_bgra_srgb_f32_tier(ref_rgba, n * 4, bgra, n, lut, 256, MW_CINEMA_TIER_BASE);

        for (size_t ti = 0; ti < 4; ++ti) {
            uint32_t t = tiers[ti];
            float tol = t == MW_CINEMA_TIER_SCALAR ? 1e-6f : 0.0f;
            mw_cinema_encode_srgb_f32_tier(dst, n, src, n, t);
            check_close("encode_srgb", dst, ref_srgb, n, tol);

            mw_cinema_grade_vig_srgb_f32_tier(dst, n, src, n, glow, n, gain, n, t);
            check_close("grade_vig_srgb", dst, ref_grade, n, tol);

            mw_cinema_grain_dither_row_f32_tier(gr, n, di, n, 11u, 22u, 33u, 44u, 55u, 66u, t);
            check_close("grain", gr, ref_gr, n, tol);
            check_close("dith", di, ref_di, n, 0.0f);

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
        printf("GPU available: %s — running live resident-VRAM tests...\n", mw_cinema_gpu_device_name());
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
        check_post_gpu(w, h, lut);
        check_post_gpu(301, 37, lut);
        check_develop_gpu(301, 9);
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
        printf("GPU post parity, develop neutral axis, glow and MALLOW_GPU=0 fallback PASS\n");
    } else {
        printf("GPU not available (or MALLOW_GPU=0) — skipped live GPU tests.\n");
    }
    return 0;
}
