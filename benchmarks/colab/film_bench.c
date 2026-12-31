/*
 * Times the Mallow kernels behind Bloodshot's film post-processing, one CPU thread per tier against
 * the GPU, and prints one JSON object. Before timing a CPU/GPU pair it checks that both computed the
 * same thing. It exits non-zero if there is no GPU that can load Mallow's PTX, because the packages
 * would otherwise fall back to the CPU without saying so.
 *
 *   film_bench [frames]      default 150
 */
#define _GNU_SOURCE
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "mallow_audio.h"
#include "mallow_bloom.h"
#include "mallow_blur.h"
#include "mallow_cinema.h"
#include "mallow_search.h"

enum { W = 1920, H = 1080, PX = W * H, ROW = W * 4, FIR_OUT = 48000 * 5, FIR_IR = 256, HAY = 64 << 20, MAX_REPS = 4096 };
static const char *const TIER[] = { "scalar", "base", "avx2", "avx512" };

static double now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e3 + (double)t.tv_nsec / 1e6;
}

static int by_value(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static void die(const char *why) {
    fprintf(stderr, "film_bench: %s\n", why);
    exit(1);
}

static void *buffer(size_t bytes) {
    void *p = aligned_alloc(64, (bytes + 63) / 64 * 64);
    if (!p) die("out of memory");
    memset(p, 0, bytes);
    return p;
}

static double samples[MAX_REPS];
static int results;

static void report(const char *name, const char *engine, int reps, double bytes) {
    qsort(samples, (size_t)reps, sizeof(double), by_value);
    double mid = reps % 2 ? samples[reps / 2] : (samples[reps / 2 - 1] + samples[reps / 2]) / 2;
    printf("%s\n    {\"case\": \"%s\", \"engine\": \"%s\", \"reps\": %d, \"median_ms\": %.4f, \"min_ms\": %.4f, "
           "\"max_ms\": %.4f, \"bytes\": %.0f}",
           results++ ? "," : "", name, engine, reps, mid, samples[0], samples[reps - 1], bytes);
    fflush(stdout);
}

/* Two warm-up calls, then `reps` timed ones. `call` is an expression. */
#define TIME(name, engine, reps, bytes, call) do { \
    for (int i_ = -2; i_ < (reps); ++i_) { \
        double t_ = now_ms(); \
        call; \
        if (i_ >= 0) samples[i_] = now_ms() - t_; \
    } \
    report(name, engine, reps, (double)(bytes)); \
} while (0)

static void near_f32(const char *what, const float *a, const float *b, size_t n, float tol) {
    for (size_t i = 0; i < n; ++i) {
        if (!(fabsf(a[i] - b[i]) <= tol)) {
            fprintf(stderr, "film_bench: %s[%zu]: %g and %g differ\n", what, i, a[i], b[i]);
            exit(1);
        }
    }
}

static uint32_t hash32(uint32_t h) {
    h = (h ^ (h >> 16)) * 2146121005u;
    h = (h ^ (h >> 15)) * 2221713035u;
    return h ^ (h >> 16);
}

static float clamp01(float x) { return x < 0.0f ? 0.0f : x > 1.0f ? 1.0f : x; }

/* The GPU grade without glow, from the CPU kernels. The vignette table is made once for the film.
 * The last loop, which dithers and packs a row, is plain C on every tier. */
static float *vignette, *no_glow;

static void grade_cpu(uint32_t *out, const uint32_t *in, const float *lut, uint32_t tier) {
    static float lin[ROW], enc[ROW], grain[W], dith[W];
    for (uint32_t y = 0; y < H; ++y) {
        const uint32_t *src = in + (size_t)y * W;
        uint32_t *dst = out + (size_t)y * W;
        mw_cinema_load_bgra_srgb_f32_tier(lin, ROW, src, W, lut, 256, tier);
        mw_cinema_grade_vig_srgb_f32_tier(enc, ROW, lin, ROW, no_glow, ROW, vignette + (size_t)y * ROW, ROW, tier);
        mw_cinema_grain_dither_row_f32_tier(grain, W, dith, W, 0, 0, 0, 0, hash32(y + 1374496523u),
                                            hash32(y + 3039394381u), tier);
        for (uint32_t x = 0; x < W; ++x) {
            uint32_t px = src[x] & 0xFF000000u;
            for (uint32_t c = 0; c < 3; ++c) {
                float e = enc[x * 4 + c], edge = clamp01(255.0f * fminf(e, 1.0f - e));
                px |= (uint32_t)(255.0f * clamp01(e + dith[x] * edge) + 0.5f) << (16 - 8 * c);
            }
            dst[x] = px;
        }
    }
}

static void grade_gpu(uint32_t *out, const uint32_t *in, const float *lut, const mw_cinema_post_cfg_t *cfg) {
    memcpy(out, in, (size_t)PX * 4);
    if (!mw_cinema_post_bgra_gpu((uint8_t *)out, lut, cfg)) die("the grade did not run on the GPU");
}

static void film(int frames) {
    float lut[256];
    for (int i = 0; i < 256; ++i) {
        float c = (float)i / 255.0f;
        lut[i] = c <= 0.04045f ? c / 12.92f : powf((c + 0.055f) / 1.055f, 2.4f);
    }
    uint32_t *in = buffer((size_t)PX * 4), *cpu = buffer((size_t)PX * 4), *gpu = buffer((size_t)PX * 4);
    vignette = buffer((size_t)H * ROW * sizeof(float));
    no_glow = buffer(ROW * sizeof(float));
    const float falloff = 0.15f, aspect = (float)W / (float)H, r2 = 4.0f / (aspect * aspect + 1.0f);
    for (uint32_t y = 0; y < H; ++y) {
        for (uint32_t x = 0; x < W; ++x) {
            in[y * W + x] = 0xFF000000u | (x * 255u / W) << 16 | (y * 255u / H) << 8 | (x * 7u + y * 13u) % 256u;
            float dx = (((float)x + 0.5f) / (float)W - 0.5f) * aspect, dy = ((float)y + 0.5f) / (float)H - 0.5f;
            float v = 1.0f / (1.0f + falloff * (dx * dx + dy * dy) * r2);
            for (int c = 0; c < 4; ++c) vignette[((size_t)y * W + x) * 4 + (size_t)c] = v * v;
        }
    }
    mw_cinema_post_cfg_t cfg = {
        .width = W, .height = H, .th = 0.5f, .knee = 0.25f, .inv_4k = 1.0f / (1.0f + 1e-5f),
        .sigma_core = 2.5f, .sigma_tail = 4.33f, .falloff = falloff, .amb_u = 0.5f, .amb_v = 0.5f, .inv_r2 = 4.0f
    };
    grade_gpu(gpu, in, lut, &cfg);
    for (uint32_t t = 0; t <= mw_cinema_hw_tier(); ++t) {
        grade_cpu(cpu, in, lut, t);
        for (size_t i = 0; i < (size_t)PX * 4; ++i) {
            if (abs((int)((uint8_t *)gpu)[i] - (int)((uint8_t *)cpu)[i]) > 1) die("CPU and GPU grades differ by more than one code");
        }
        TIME("grade 1080p", TIER[t], t ? frames : 5, (size_t)PX * 4, grade_cpu(cpu, in, lut, t));
    }
    TIME("grade 1080p", "gpu", frames, (size_t)PX * 4, grade_gpu(gpu, in, lut, &cfg));
    cfg.has_glow = 1;
    cfg.bloom = 0.12f; cfg.halation = 0.04f; cfg.ca = 0.5f;
    cfg.amb_r = 0.03f; cfg.amb_g = 0.02f; cfg.amb_b = 0.01f;
    cfg.grain_amt = 0.015f; cfg.grain_a = 12345u; cfg.grain_b = 67890u;
    TIME("grade, glow and grain 1080p", "gpu", frames, (size_t)PX * 4, grade_gpu(gpu, in, lut, &cfg));
    free(in); free(cpu); free(gpu); free(vignette); free(no_glow);
}

static void blur_and_bloom(void) {
    const size_t n = (size_t)PX * 4;
    float *src = buffer(n * 4), *dst = buffer(n * 4), *start = buffer(n * 4), *ref = buffer(n * 4);
    for (size_t i = 0; i < n; ++i) { src[i] = (float)(i % 251) / 251.0f; start[i] = (float)(i % 127) / 127.0f; }
    float weights[13], sum = 0.0f;
    for (int i = 0; i <= 12; ++i) { weights[i] = expf(-(float)(i * i) / 32.0f); sum += i ? 2 * weights[i] : weights[i]; }
    for (int i = 0; i <= 12; ++i) weights[i] /= sum;

    memcpy(ref, start, n * 4);
    mw_bloom_blend_lerp_rgba_f32_tier(ref, n, src, n, 0.35f, 0.2f, MW_BLOOM_TIER_SCALAR);
    for (uint32_t t = 0; t <= mw_bloom_hw_tier(); ++t) {
        memcpy(dst, start, n * 4);
        mw_bloom_blend_lerp_rgba_f32_tier(dst, n, src, n, 0.35f, 0.2f, t);
        near_f32("bloom blend", dst, ref, n, 1e-5f);
        TIME("bloom blend 1080p", TIER[t], 21, n * 4, mw_bloom_blend_lerp_rgba_f32_tier(dst, n, src, n, 0.35f, 0.2f, t));
    }
    memcpy(dst, start, n * 4);
    if (!mw_bloom_blend_lerp_rgba_f32_gpu(dst, src, PX, 0.35f, 0.2f)) die("the bloom blend did not run on the GPU");
    near_f32("bloom blend", dst, ref, n, 1e-5f);
    TIME("bloom blend 1080p", "gpu", 21, n * 4, mw_bloom_blend_lerp_rgba_f32_gpu(dst, src, PX, 0.35f, 0.2f));

    if (!mw_blur_rgba_f32_gpu(dst, src, weights, W, H, 12, 1)) die("the blur did not run on the GPU");
    TIME("gaussian blur 1080p, radius 12", "gpu", 21, n * 4, mw_blur_rgba_f32_gpu(dst, src, weights, W, H, 12, 1));
    free(src); free(dst); free(start); free(ref);
}

static void sound(void) {
    const size_t n = FIR_OUT, sn = FIR_OUT + FIR_IR - 1;
    float *src = buffer(sn * 4), *dst = buffer(n * 4), *ref = buffer(n * 4), ir[FIR_IR];
    for (size_t i = 0; i < sn; ++i) src[i] = sinf((float)i * 0.05f) * 0.5f;
    for (int i = 0; i < FIR_IR; ++i) ir[i] = expf(-(float)i / 40.0f) / 40.0f;
    mw_audio_fir_convolve_f32_tier(ref, n, src, sn, ir, FIR_IR, MW_AUDIO_TIER_SCALAR);
    for (uint32_t t = 0; t <= mw_audio_hw_tier(); ++t) {
        mw_audio_fir_convolve_f32_tier(dst, n, src, sn, ir, FIR_IR, t);
        near_f32("FIR", dst, ref, n, 1e-5f);
        TIME("audio FIR, 5 s x 256 taps", TIER[t], 21, n * 4, mw_audio_fir_convolve_f32_tier(dst, n, src, sn, ir, FIR_IR, t));
    }
    if (!mw_audio_fir_convolve_f32_gpu(dst, src, (uint32_t)sn, ir, FIR_IR, (uint32_t)n)) die("the FIR did not run on the GPU");
    near_f32("FIR", dst, ref, n, 1e-5f);
    TIME("audio FIR, 5 s x 256 taps", "gpu", 21, n * 4,
         mw_audio_fir_convolve_f32_gpu(dst, src, (uint32_t)sn, ir, FIR_IR, (uint32_t)n));
    free(src); free(dst); free(ref);
}

static void search(void) {
    uint8_t *hay = buffer(HAY);
    uint32_t x = 1;
    for (size_t i = 0; i < HAY; ++i) { x = x * 1664525u + 1013904223u; hay[i] = (uint8_t)(x >> 24); }
    volatile uint64_t got = 0;
    uint64_t want = mw_count_byte_u8_tier(hay, HAY, 10, MW_SEARCH_TIER_SCALAR);
    uint32_t top = mw_search_hw_cpu_tier();
    if (top > MW_SEARCH_TIER_AVX512) top = MW_SEARCH_TIER_AVX512;
    for (uint32_t t = 0; t <= top; ++t) {
        TIME("count a byte in 64 MiB", TIER[t], 21, HAY, got = mw_count_byte_u8_tier(hay, HAY, 10, t));
        if (got != want) die("a CPU tier miscounted");
    }
    mw_gpu_haystack_t *vram = mw_gpu_haystack_create(hay, HAY);
    if (!vram) die("the search buffer did not reach the GPU");
    TIME("count a byte in 64 MiB", "gpu, data already in VRAM", 21, HAY, got = mw_gpu_haystack_count_byte(vram, 10));
    if (got != want) die("the GPU miscounted");
    mw_gpu_haystack_destroy(vram);
    free(hay);
}

int main(int argc, char **argv) {
    int frames = argc > 1 ? atoi(argv[1]) : 150;
    if (frames < 1 || frames > MAX_REPS) die("frames must be 1 to 4096");
    if (!mw_cinema_gpu_available() || !mw_blur_gpu_available() || !mw_bloom_gpu_available() || !mw_audio_gpu_available()
        || !mw_search_gpu_available())
        die("no GPU here can load Mallow's PTX. It needs compute capability 8.0 or newer and a driver for PTX 8.5");
    printf("{\n  \"gpu\": \"%s\",\n  \"frames\": %d,\n  \"results\": [", mw_cinema_gpu_device_name(), frames);
    film(frames);
    blur_and_bloom();
    sound();
    search();
    printf("\n  ]\n}\n");
    return 0;
}
