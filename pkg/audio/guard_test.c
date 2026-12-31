// Guard-page verification test for Mallow pkg/audio across ALL CPU tiers (scalar, base, avx2, avx512, auto).
// Exercises all 5 audio f32 kernels flush against both leading and trailing PROT_NONE guard pages,
// then the `_auto` entry points: live GPU parity if there is one, and its 16-byte alignment checks.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "include/mallow_audio.h"
#include "vendor/audio_pack.h"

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
    if (leading) {
        return (float *)(void *)usable;
    }
    return (float *)(void *)(usable + data_pages * PAGE - data_bytes);
}

static void fill_wave(float *p, size_t n, float phase, float scale) {
    for (size_t i = 0; i < n; ++i) {
        float m = (float)((i * 37u + 13u) % 97u) / 97.0f;
        p[i] = (m * 2.0f - 1.0f + phase) * scale;
    }
}

static int run_tier_guard(uint32_t tier, int use_auto, int leading, uint64_t *calls_out) {
    const size_t lengths[] = {
        0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257, 513
    };
    const size_t n_lengths = sizeof(lengths) / sizeof(lengths[0]);
    const size_t ir_lens[] = { 1, 3, 4, 5, 15, 16, 17, 33 };
    const size_t n_ir = sizeof(ir_lens) / sizeof(ir_lens[0]);
    uint64_t calls = 0;

    for (size_t li = 0; li < n_lengths; ++li) {
        size_t n = lengths[li];
        void *dm = NULL, *sm = NULL, *em = NULL;
        size_t db = 0, sb = 0, eb = 0;
        float *dst = alloc_guarded(leading, n, &dm, &db);
        float *src = alloc_guarded(leading, n, &sm, &sb);
        float *env = alloc_guarded(leading, n, &em, &eb);
        if (!dst || !src || !env) return 1;

        // 1. mix_scaled
        fill_wave(dst, n, 0.1f, 0.75f);
        fill_wave(src, n, -0.2f, 0.9f);
        if (use_auto) mw_audio_mix_scaled_f32(dst, n, src, n, 0.625f);
        else mw_audio_mix_scaled_f32_tier(dst, n, src, n, 0.625f, tier);
        ++calls;
        for (size_t i = 0; i < n; ++i) {
            float d0 = (((float)((i * 37u + 13u) % 97u) / 97.0f) * 2.0f - 1.0f + 0.1f) * 0.75f;
            float s0 = (((float)((i * 37u + 13u) % 97u) / 97.0f) * 2.0f - 1.0f - 0.2f) * 0.9f;
            float exp = d0 + s0 * 0.625f;
            if (fabsf(dst[i] - exp) > 1e-5f) {
                fprintf(stderr, "FAIL mix_scaled tier=%u auto=%d lead=%d n=%zu i=%zu\n", tier, use_auto, leading, n, i);
                return 10;
            }
        }

        // 2. mix_ducked
        fill_wave(dst, n, 0.1f, 0.75f);
        fill_wave(src, n, -0.2f, 0.9f);
        fill_wave(env, n, 0.5f, 0.5f);
        if (use_auto) mw_audio_mix_ducked_f32(dst, n, src, n, env, n, 0.45f);
        else mw_audio_mix_ducked_f32_tier(dst, n, src, n, env, n, 0.45f, tier);
        ++calls;
        for (size_t i = 0; i < n; ++i) {
            float d0 = (((float)((i * 37u + 13u) % 97u) / 97.0f) * 2.0f - 1.0f + 0.1f) * 0.75f;
            float s0 = (((float)((i * 37u + 13u) % 97u) / 97.0f) * 2.0f - 1.0f - 0.2f) * 0.9f;
            float e0 = (((float)((i * 37u + 13u) % 97u) / 97.0f) * 2.0f - 1.0f + 0.5f) * 0.5f;
            float exp = d0 + s0 * (e0 * 0.45f);
            if (fabsf(dst[i] - exp) > 1e-5f) {
                fprintf(stderr, "FAIL mix_ducked tier=%u auto=%d lead=%d n=%zu i=%zu\n", tier, use_auto, leading, n, i);
                return 11;
            }
        }

        // 3. clip (exact 0 ULP, including NaN -> lo)
        fill_wave(src, n, 0.0f, 2.5f);
        if (n > 0) src[n / 2] = NAN;
        if (use_auto) mw_audio_clip_f32(dst, n, src, n, -0.8f, 0.8f);
        else mw_audio_clip_f32_tier(dst, n, src, n, -0.8f, 0.8f, tier);
        ++calls;
        for (size_t i = 0; i < n; ++i) {
            float x = src[i];
            float y = (x > -0.8f) ? x : -0.8f;
            float exp = (y < 0.8f) ? y : 0.8f;
            uint32_t got_b = 0, exp_b = 0;
            memcpy(&got_b, &dst[i], 4);
            memcpy(&exp_b, &exp, 4);
            if (got_b != exp_b) {
                fprintf(stderr, "FAIL clip tier=%u auto=%d lead=%d n=%zu i=%zu got=0x%08x exp=0x%08x\n",
                        tier, use_auto, leading, n, i, got_b, exp_b);
                return 12;
            }
        }

        // 4. rms_sum_sq
        fill_wave(src, n, 0.05f, 0.6f);
        float got_rms = use_auto ? mw_audio_rms_sum_sq_f32(src, n) : mw_audio_rms_sum_sq_f32_tier(src, n, tier);
        ++calls;
        double ref_rms = 0.0;
        for (size_t i = 0; i < n; ++i) ref_rms += (double)src[i] * (double)src[i];
        if (fabs((double)got_rms - ref_rms) > 1e-3 + 1e-5 * ref_rms) {
            fprintf(stderr, "FAIL rms_sum_sq tier=%u auto=%d lead=%d n=%zu got=%f exp=%f\n",
                    tier, use_auto, leading, n, got_rms, (float)ref_rms);
            return 13;
        }

        munmap(dm, db);
        munmap(sm, sb);
        munmap(em, eb);

        // 5. fir_convolve across IR lengths
        for (size_t ii = 0; ii < n_ir; ++ii) {
            size_t m = ir_lens[ii];
            size_t slen = n == 0 ? 0 : (n + m - 1);
            void *fdm = NULL, *fsm = NULL, *fim = NULL;
            size_t fdb = 0, fsb = 0, fib = 0;
            float *fdst = alloc_guarded(leading, n, &fdm, &fdb);
            float *fsrc = alloc_guarded(leading, slen, &fsm, &fsb);
            float *fir  = alloc_guarded(leading, m, &fim, &fib);
            if (!fdst || !fsrc || !fir) return 2;

            fill_wave(fsrc, slen, 0.0f, 0.5f);
            fill_wave(fir, m, 0.1f, 0.25f);
            if (use_auto) mw_audio_fir_convolve_f32(fdst, n, fsrc, slen, fir, m);
            else mw_audio_fir_convolve_f32_tier(fdst, n, fsrc, slen, fir, m, tier);
            ++calls;
            for (size_t j = 0; j < n; ++j) {
                double acc = 0.0;
                for (size_t k = 0; k < m; ++k) acc += (double)fsrc[j + k] * (double)fir[k];
                if (fabs((double)fdst[j] - acc) > 1e-4) {
                    fprintf(stderr, "FAIL fir tier=%u auto=%d lead=%d n=%zu m=%zu j=%zu\n",
                            tier, use_auto, leading, n, m, j);
                    return 14;
                }
            }
            munmap(fdm, fdb);
            munmap(fsm, fsb);
            munmap(fim, fib);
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

#define CHECK_TIER(name, want_gpu) do { \
        if ((mw_audio_pack_active_tier() == MW_TIER_GPU) != (want_gpu)) { \
            fprintf(stderr, "FAIL %s n=%zu offsets=%zu,%zu,%zu ran on %s\n", \
                    name, n, od, os, oe, mw_audio_pack_tier_name()); \
            return 20; \
        } \
    } while (0)

static int check_close(const char *name, const float *got, const float *want, size_t n, float tol) {
    for (size_t i = 0; i < n; ++i) {
        if (!(fabsf(got[i] - want[i]) <= tol)) {
            fprintf(stderr, "FAIL GPU %s n=%zu i=%zu got=%g exp=%g\n", name, n, i, got[i], want[i]);
            return 1;
        }
    }
    return 0;
}

/* The `_auto` entry points at one length, with each buffer some floats past a 16-byte boundary. */
static int run_auto_case(int has_gpu, size_t n, size_t od, size_t os, size_t oe) {
    enum { IR_LEN = 33 };
    size_t slen = n + IR_LEN - 1;
    void *db, *sb, *eb, *rb;
    float *dst = alloc_at(n, od, &db), *src = alloc_at(slen, os, &sb);
    float *env = alloc_at(n, oe, &eb), *ref = alloc_at(n, 0, &rb);
    float ir[IR_LEN];
    fill_wave(ir, IR_LEN, 0.1f, 0.05f);
    fill_wave(env, n, 0.5f, 0.5f);
    fill_wave(src, slen, -0.2f, 0.9f);

    /* These read their buffers 16 bytes at a time, so every buffer must be aligned. */
    fill_wave(dst, n, 0.1f, 0.75f);
    memcpy(ref, dst, n * sizeof(float));
    mw_audio_mix_scaled_f32_auto(dst, n, src, n, 0.625f);
    CHECK_TIER("mix_scaled", has_gpu && od % 4 == 0 && os % 4 == 0);
    mw_audio_mix_scaled_f32_tier(ref, n, src, n, 0.625f, MW_AUDIO_TIER_SCALAR);
    if (check_close("mix_scaled", dst, ref, n, 1e-6f)) return 21;

    fill_wave(dst, n, 0.1f, 0.75f);
    memcpy(ref, dst, n * sizeof(float));
    mw_audio_mix_ducked_f32_auto(dst, n, src, n, env, n, 0.45f);
    CHECK_TIER("mix_ducked", has_gpu && od % 4 == 0 && os % 4 == 0 && oe % 4 == 0);
    mw_audio_mix_ducked_f32_tier(ref, n, src, n, env, n, 0.45f, MW_AUDIO_TIER_SCALAR);
    if (check_close("mix_ducked", dst, ref, n, 1e-6f)) return 22;

    double want = 0.0;
    for (size_t i = 0; i < n; ++i) want += (double)src[i] * (double)src[i];
    float got = mw_audio_rms_sum_sq_f32_auto(src, n);
    CHECK_TIER("rms_sum_sq", has_gpu && os % 4 == 0);
    if (!(fabs((double)got - want) <= 1e-3 + 1e-5 * want)) {
        fprintf(stderr, "FAIL GPU rms_sum_sq n=%zu got=%g exp=%g\n", n, (double)got, want);
        return 23;
    }

    /* These read one float at a time, so any address will do. */
    mw_audio_fir_convolve_f32_auto(dst, n, src, slen, ir, IR_LEN);
    CHECK_TIER("fir_convolve", has_gpu);
    mw_audio_fir_convolve_f32_tier(ref, n, src, slen, ir, IR_LEN, MW_AUDIO_TIER_SCALAR);
    if (check_close("fir_convolve", dst, ref, n, 1e-5f)) return 24;

    fill_wave(src, n, 0.0f, 2.5f);
    src[n / 2] = NAN;
    mw_audio_clip_f32_auto(dst, n, src, n, -0.8f, 0.8f);
    CHECK_TIER("clip", has_gpu);
    mw_audio_clip_f32_tier(ref, n, src, n, -0.8f, 0.8f, MW_AUDIO_TIER_SCALAR);
    if (memcmp(dst, ref, n * sizeof(float)) != 0) {
        fprintf(stderr, "FAIL GPU clip n=%zu is not bit-exact\n", n);
        return 25;
    }

    free(db);
    free(sb);
    free(eb);
    free(rb);
    return 0;
}

static int run_auto_suite(void) {
    int has_gpu = mw_audio_gpu_available();
    printf("GPU probe: available=%d device=\"%s\"\n", has_gpu, mw_audio_gpu_device_name());
    const size_t lengths[] = { 1, 3, 4, 5, 255, 256, 257, 1023, 1024, 1025, 4099, 65537 };
    for (size_t li = 0; li < sizeof(lengths) / sizeof(lengths[0]); ++li) {
        int rc = run_auto_case(has_gpu, lengths[li], 0, 0, 0);
        if (rc != 0) return rc;
    }
    for (size_t off = 0; off < 64; ++off) {
        int rc = run_auto_case(has_gpu, 1021, off % 4, off / 4 % 4, off / 16);
        if (rc != 0) return rc;
    }
    printf("PASS _auto parity with the scalar tier; requires_align16 buffers reach the GPU only when aligned\n");
    return 0;
}

int main(void) {
    if (sysconf(_SC_PAGESIZE) != PAGE) {
        puts("SKIP guard_test (requires 4096-byte pages)");
        return 0;
    }
    uint32_t hw = mw_audio_hw_tier();
    printf("pkg/audio guard_test: hw_tier=%s active_tier=%s\n",
           mw_audio_tier_name(hw), mw_audio_tier_name(mw_audio_active_tier()));

    const uint32_t tiers[] = {
        MW_AUDIO_TIER_SCALAR, MW_AUDIO_TIER_BASE, MW_AUDIO_TIER_AVX2, MW_AUDIO_TIER_AVX512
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
    return run_auto_suite();
}
