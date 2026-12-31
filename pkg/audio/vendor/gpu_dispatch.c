/*
 * Mallow pkg/audio zero-SDK NVIDIA CUDA GPU dispatcher (dlopen("libcuda.so.1")).
 *
 * - Zero link-time -lcuda dependency; silently returns 0 (fallback to CPU SIMD)
 *   if no NVIDIA GPU/driver is available, if MALLOW_GPU=0, or CUDA_VISIBLE_DEVICES="".
 * - Loads all 5 Lean-4 PTX-certified (PTP1) kernels embedded in audio_ptx_embed.h:
 *     1. mw_gpu_audio_mix_scaled_f32
 *     2. mw_gpu_audio_mix_ducked_f32
 *     3. mw_gpu_audio_clip_f32
 *     4. mw_gpu_audio_rms_sum_sq_f32
 *     5. mw_gpu_audio_fir_convolve_f32
 */
#define _GNU_SOURCE
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../include/mallow_audio.h"

#if defined(__linux__)
#include <dlfcn.h>
#include <pthread.h>
#include "audio_ptx_embed.h"

typedef int CUresult;
typedef int CUdevice;
typedef void *CUcontext;
typedef void *CUmodule;
typedef void *CUfunction;
typedef void *CUstream;
typedef uint64_t CUdeviceptr;

#define CUDA_SUCCESS 0
#define MW_AUDIO_WG 256u

typedef CUresult (*fn_cuInit)(unsigned int);
typedef CUresult (*fn_cuDeviceGetCount)(int *);
typedef CUresult (*fn_cuDeviceGet)(CUdevice *, int);
typedef CUresult (*fn_cuDeviceGetName)(char *, int, CUdevice);
typedef CUresult (*fn_cuCtxCreate_v2)(CUcontext *, unsigned int, CUdevice);
typedef CUresult (*fn_cuCtxSetCurrent)(CUcontext);
typedef CUresult (*fn_cuModuleLoadDataEx)(CUmodule *, const void *, unsigned int, unsigned int *, void **);
typedef CUresult (*fn_cuModuleGetFunction)(CUfunction *, CUmodule, const char *);
typedef CUresult (*fn_cuMemAlloc_v2)(CUdeviceptr *, size_t);
typedef CUresult (*fn_cuMemFree_v2)(CUdeviceptr);
typedef CUresult (*fn_cuMemcpyHtoD_v2)(CUdeviceptr, const void *, size_t);
typedef CUresult (*fn_cuMemcpyDtoH_v2)(void *, CUdeviceptr, size_t);
typedef CUresult (*fn_cuLaunchKernel)(CUfunction,
    unsigned int, unsigned int, unsigned int,
    unsigned int, unsigned int, unsigned int,
    unsigned int, CUstream, void **, void **);

typedef struct {
    void *dl;
    fn_cuInit cuInit;
    fn_cuDeviceGetCount cuDeviceGetCount;
    fn_cuDeviceGet cuDeviceGet;
    fn_cuDeviceGetName cuDeviceGetName;
    fn_cuCtxCreate_v2 cuCtxCreate;
    fn_cuCtxSetCurrent cuCtxSetCurrent;
    fn_cuModuleLoadDataEx cuModuleLoadDataEx;
    fn_cuModuleGetFunction cuModuleGetFunction;
    fn_cuMemAlloc_v2 cuMemAlloc;
    fn_cuMemFree_v2 cuMemFree;
    fn_cuMemcpyHtoD_v2 cuMemcpyHtoD;
    fn_cuMemcpyDtoH_v2 cuMemcpyDtoH;
    fn_cuLaunchKernel cuLaunchKernel;

    CUcontext ctx;
    CUmodule mod_mix, mod_duck, mod_clip, mod_rms, mod_fir;
    CUfunction fn_mix, fn_duck, fn_clip, fn_rms, fn_fir;

    CUdeviceptr d_a, d_b, d_c;
    size_t d_cap;
    float *h_sums;
    size_t h_sums_cap;

    char dev_name[256];
    int probed;
    int available;
} MwAudioGpu;

static pthread_mutex_t g_mu = PTHREAD_MUTEX_INITIALIZER;
static MwAudioGpu g_gpu;

static int gpu_env_disabled(void) {
    const char *mg = getenv("MALLOW_GPU");
    if (mg && strcmp(mg, "0") == 0) return 1;
    const char *cvd = getenv("CUDA_VISIBLE_DEVICES");
    if (cvd && (cvd[0] == '\0' || strcmp(cvd, "-1") == 0 || strcmp(cvd, "NoDevFiles") == 0)) return 1;
    return 0;
}

static int gpu_init_locked(void) {
    if (gpu_env_disabled()) return 0;
    if (g_gpu.probed) return g_gpu.available;
    g_gpu.probed = 1;
    g_gpu.available = 0;

    const char *cands[3] = { "libcuda.so.1", "/usr/lib/libcuda.so.1", "/usr/lib64/libcuda.so.1" };
    void *h = NULL;
    for (int i = 0; i < 3; ++i) {
        h = dlopen(cands[i], RTLD_LAZY | RTLD_LOCAL);
        if (h) break;
    }
    if (!h) return 0;
    g_gpu.dl = h;

#define LOAD_SYM(field, sym) do { \
    void *_p = dlsym(h, sym); \
    if (!_p) return 0; \
    memcpy(&g_gpu.field, &_p, sizeof(g_gpu.field)); \
} while (0)
    LOAD_SYM(cuInit, "cuInit");
    LOAD_SYM(cuDeviceGetCount, "cuDeviceGetCount");
    LOAD_SYM(cuDeviceGet, "cuDeviceGet");
    LOAD_SYM(cuDeviceGetName, "cuDeviceGetName");
    LOAD_SYM(cuCtxCreate, "cuCtxCreate_v2");
    LOAD_SYM(cuCtxSetCurrent, "cuCtxSetCurrent");
    LOAD_SYM(cuModuleLoadDataEx, "cuModuleLoadDataEx");
    LOAD_SYM(cuModuleGetFunction, "cuModuleGetFunction");
    LOAD_SYM(cuMemAlloc, "cuMemAlloc_v2");
    LOAD_SYM(cuMemFree, "cuMemFree_v2");
    LOAD_SYM(cuMemcpyHtoD, "cuMemcpyHtoD_v2");
    LOAD_SYM(cuMemcpyDtoH, "cuMemcpyDtoH_v2");
    LOAD_SYM(cuLaunchKernel, "cuLaunchKernel");
#undef LOAD_SYM

    if (g_gpu.cuInit(0) != CUDA_SUCCESS) return 0;
    int count = 0;
    if (g_gpu.cuDeviceGetCount(&count) != CUDA_SUCCESS || count <= 0) return 0;
    CUdevice dev = 0;
    if (g_gpu.cuDeviceGet(&dev, 0) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuDeviceGetName(g_gpu.dev_name, (int)sizeof(g_gpu.dev_name), dev) != CUDA_SUCCESS) {
        snprintf(g_gpu.dev_name, sizeof(g_gpu.dev_name), "NVIDIA CUDA GPU");
    }
    if (g_gpu.cuCtxCreate(&g_gpu.ctx, 0, dev) != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_mix, MW_PTX_AUDIO_MIX, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_mix, g_gpu.mod_mix, "mw_gpu_audio_mix_scaled_f32") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_duck, MW_PTX_AUDIO_DUCK, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_duck, g_gpu.mod_duck, "mw_gpu_audio_mix_ducked_f32") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_clip, MW_PTX_AUDIO_CLIP, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_clip, g_gpu.mod_clip, "mw_gpu_audio_clip_f32") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_rms, MW_PTX_AUDIO_RMS, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_rms, g_gpu.mod_rms, "mw_gpu_audio_rms_sum_sq_f32") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_fir, MW_PTX_AUDIO_FIR, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_fir, g_gpu.mod_fir, "mw_gpu_audio_fir_convolve_f32") != CUDA_SUCCESS) return 0;

    g_gpu.available = 1;
    return 1;
}

static int ensure_bufs_locked(size_t bytes) {
    if (bytes > g_gpu.d_cap) {
        if (g_gpu.d_a) { g_gpu.cuMemFree(g_gpu.d_a); g_gpu.d_a = 0; }
        if (g_gpu.d_b) { g_gpu.cuMemFree(g_gpu.d_b); g_gpu.d_b = 0; }
        if (g_gpu.d_c) { g_gpu.cuMemFree(g_gpu.d_c); g_gpu.d_c = 0; }
        g_gpu.d_cap = 0;
        if (g_gpu.cuMemAlloc(&g_gpu.d_a, bytes) != CUDA_SUCCESS) return 0;
        if (g_gpu.cuMemAlloc(&g_gpu.d_b, bytes) != CUDA_SUCCESS) { g_gpu.cuMemFree(g_gpu.d_a); g_gpu.d_a = 0; return 0; }
        if (g_gpu.cuMemAlloc(&g_gpu.d_c, bytes) != CUDA_SUCCESS) {
            g_gpu.cuMemFree(g_gpu.d_a); g_gpu.cuMemFree(g_gpu.d_b); g_gpu.d_a = g_gpu.d_b = 0; return 0;
        }
        g_gpu.d_cap = bytes;
    }
    if ((g_gpu.d_a & 15ull) != 0 || (g_gpu.d_b & 15ull) != 0 || (g_gpu.d_c & 15ull) != 0) return 0;
    return 1;
}

int mw_audio_gpu_available(void) {
    pthread_mutex_lock(&g_mu);
    int ok = gpu_init_locked();
    pthread_mutex_unlock(&g_mu);
    return ok;
}

const char *mw_audio_gpu_device_name(void) {
    pthread_mutex_lock(&g_mu);
    int ok = gpu_init_locked();
    const char *name = ok ? g_gpu.dev_name : "";
    pthread_mutex_unlock(&g_mu);
    return name;
}

int mw_audio_mix_scaled_f32_gpu(float *dst, const float *src, uint32_t n, float gain) {
    if (!dst || !src || n == 0) return 0;
    size_t bytes = (size_t)n * sizeof(float);
    uint64_t len = (uint64_t)n;

    pthread_mutex_lock(&g_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    if (!ensure_bufs_locked(bytes)) { pthread_mutex_unlock(&g_mu); return 0; }

    int ok = (g_gpu.cuMemcpyHtoD(g_gpu.d_a, dst, bytes) == CUDA_SUCCESS);
    if (ok && g_gpu.cuMemcpyHtoD(g_gpu.d_b, src, bytes) != CUDA_SUCCESS) ok = 0;
    if (ok) {
        unsigned int gx = ((n + 3u) / 4u + MW_AUDIO_WG - 1u) / MW_AUDIO_WG;
        if (gx == 0) gx = 1;
        uint64_t dp = (uint64_t)g_gpu.d_a, sp = (uint64_t)g_gpu.d_b;
        void *p[6] = { &dp, &len, &sp, &len, &n, &gain };
        if (g_gpu.cuLaunchKernel(g_gpu.fn_mix, gx, 1, 1, MW_AUDIO_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
    }
    if (ok && g_gpu.cuMemcpyDtoH(dst, g_gpu.d_a, bytes) != CUDA_SUCCESS) ok = 0;
    pthread_mutex_unlock(&g_mu);
    return ok;
}

int mw_audio_mix_ducked_f32_gpu(float *dst, const float *src, const float *env, uint32_t n, float gain) {
    if (!dst || !src || !env || n == 0) return 0;
    size_t bytes = (size_t)n * sizeof(float);
    uint64_t len = (uint64_t)n;

    pthread_mutex_lock(&g_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    if (!ensure_bufs_locked(bytes)) { pthread_mutex_unlock(&g_mu); return 0; }

    int ok = (g_gpu.cuMemcpyHtoD(g_gpu.d_a, dst, bytes) == CUDA_SUCCESS);
    if (ok && g_gpu.cuMemcpyHtoD(g_gpu.d_b, src, bytes) != CUDA_SUCCESS) ok = 0;
    if (ok && g_gpu.cuMemcpyHtoD(g_gpu.d_c, env, bytes) != CUDA_SUCCESS) ok = 0;
    if (ok) {
        unsigned int gx = ((n + 3u) / 4u + MW_AUDIO_WG - 1u) / MW_AUDIO_WG;
        if (gx == 0) gx = 1;
        uint64_t dp = (uint64_t)g_gpu.d_a, sp = (uint64_t)g_gpu.d_b, ep = (uint64_t)g_gpu.d_c;
        void *p[8] = { &dp, &len, &sp, &len, &ep, &len, &n, &gain };
        if (g_gpu.cuLaunchKernel(g_gpu.fn_duck, gx, 1, 1, MW_AUDIO_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
    }
    if (ok && g_gpu.cuMemcpyDtoH(dst, g_gpu.d_a, bytes) != CUDA_SUCCESS) ok = 0;
    pthread_mutex_unlock(&g_mu);
    return ok;
}

int mw_audio_clip_f32_gpu(float *dst, const float *src, uint32_t n, float lo, float hi) {
    if (!dst || !src || n == 0) return 0;
    size_t bytes = (size_t)n * sizeof(float);
    uint64_t len = (uint64_t)n;

    pthread_mutex_lock(&g_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    if (!ensure_bufs_locked(bytes)) { pthread_mutex_unlock(&g_mu); return 0; }

    int ok = (g_gpu.cuMemcpyHtoD(g_gpu.d_b, src, bytes) == CUDA_SUCCESS);
    if (ok) {
        unsigned int gx = (n + MW_AUDIO_WG - 1u) / MW_AUDIO_WG;
        uint64_t dp = (uint64_t)g_gpu.d_a, sp = (uint64_t)g_gpu.d_b;
        void *p[7] = { &dp, &len, &sp, &len, &n, &lo, &hi };
        if (g_gpu.cuLaunchKernel(g_gpu.fn_clip, gx, 1, 1, MW_AUDIO_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
    }
    if (ok && g_gpu.cuMemcpyDtoH(dst, g_gpu.d_a, bytes) != CUDA_SUCCESS) ok = 0;
    pthread_mutex_unlock(&g_mu);
    return ok;
}

int mw_audio_rms_sum_sq_f32_gpu(const float *src, uint32_t n, float *out_sum_sq) {
    if (!src || !out_sum_sq) return 0;
    if (n == 0) { *out_sum_sq = 0.0f; return 1; }
    size_t bytes = (size_t)n * sizeof(float);
    uint64_t len = (uint64_t)n;
    unsigned int blocks = ((n + 3u) / 4u + MW_AUDIO_WG - 1u) / MW_AUDIO_WG;
    if (blocks == 0) blocks = 1;
    uint64_t blk_len = (uint64_t)blocks;
    size_t sum_bytes = (size_t)blocks * sizeof(float);
    size_t need = bytes > sum_bytes ? bytes : sum_bytes;

    pthread_mutex_lock(&g_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    if (!ensure_bufs_locked(need)) { pthread_mutex_unlock(&g_mu); return 0; }
    if (blocks > g_gpu.h_sums_cap) {
        float *p = (float *)realloc(g_gpu.h_sums, sum_bytes);
        if (!p) { pthread_mutex_unlock(&g_mu); return 0; }
        g_gpu.h_sums = p;
        g_gpu.h_sums_cap = blocks;
    }

    int ok = (g_gpu.cuMemcpyHtoD(g_gpu.d_a, src, bytes) == CUDA_SUCCESS);
    if (ok) {
        uint64_t sp = (uint64_t)g_gpu.d_a, bp = (uint64_t)g_gpu.d_b;
        void *p[5] = { &sp, &len, &bp, &blk_len, &n };
        if (g_gpu.cuLaunchKernel(g_gpu.fn_rms, blocks, 1, 1, MW_AUDIO_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
    }
    if (ok && g_gpu.cuMemcpyDtoH(g_gpu.h_sums, g_gpu.d_b, sum_bytes) != CUDA_SUCCESS) ok = 0;
    if (ok) {
        double acc = 0.0;
        for (unsigned int i = 0; i < blocks; ++i) acc += (double)g_gpu.h_sums[i];
        *out_sum_sq = (float)acc;
    }
    pthread_mutex_unlock(&g_mu);
    return ok;
}

int mw_audio_fir_convolve_f32_gpu(float *dst, const float *src, uint32_t src_n,
                                  const float *ir, uint32_t ir_n, uint32_t dst_n) {
    if (!dst || !src || !ir || dst_n == 0 || ir_n == 0 || src_n < dst_n + ir_n - 1u) return 0;
    size_t max_bytes = (size_t)src_n * sizeof(float);
    if ((size_t)ir_n * sizeof(float) > max_bytes) max_bytes = (size_t)ir_n * sizeof(float);
    uint64_t d_len = (uint64_t)dst_n, s_len = (uint64_t)src_n, i_len = (uint64_t)ir_n;

    pthread_mutex_lock(&g_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    if (!ensure_bufs_locked(max_bytes)) { pthread_mutex_unlock(&g_mu); return 0; }

    int ok = (g_gpu.cuMemcpyHtoD(g_gpu.d_b, src, (size_t)src_n * sizeof(float)) == CUDA_SUCCESS);
    if (ok && g_gpu.cuMemcpyHtoD(g_gpu.d_c, ir, (size_t)ir_n * sizeof(float)) != CUDA_SUCCESS) ok = 0;
    if (ok) {
        unsigned int gx = (dst_n + MW_AUDIO_WG - 1u) / MW_AUDIO_WG;
        uint64_t dp = (uint64_t)g_gpu.d_a, sp = (uint64_t)g_gpu.d_b, ip = (uint64_t)g_gpu.d_c;
        void *p[8] = { &dp, &d_len, &sp, &s_len, &ip, &i_len, &dst_n, &ir_n };
        if (g_gpu.cuLaunchKernel(g_gpu.fn_fir, gx, 1, 1, MW_AUDIO_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
    }
    if (ok && g_gpu.cuMemcpyDtoH(dst, g_gpu.d_a, (size_t)dst_n * sizeof(float)) != CUDA_SUCCESS) ok = 0;
    pthread_mutex_unlock(&g_mu);
    return ok;
}

#else

int mw_audio_gpu_available(void) { return 0; }
const char *mw_audio_gpu_device_name(void) { return ""; }
int mw_audio_mix_scaled_f32_gpu(float *dst, const float *src, uint32_t n, float gain) {
    (void)dst; (void)src; (void)n; (void)gain; return 0;
}
int mw_audio_mix_ducked_f32_gpu(float *dst, const float *src, const float *env, uint32_t n, float gain) {
    (void)dst; (void)src; (void)env; (void)n; (void)gain; return 0;
}
int mw_audio_clip_f32_gpu(float *dst, const float *src, uint32_t n, float lo, float hi) {
    (void)dst; (void)src; (void)n; (void)lo; (void)hi; return 0;
}
int mw_audio_rms_sum_sq_f32_gpu(const float *src, uint32_t n, float *out_sum_sq) {
    (void)src; (void)n; (void)out_sum_sq; return 0;
}
int mw_audio_fir_convolve_f32_gpu(float *dst, const float *src, uint32_t src_n,
                                  const float *ir, uint32_t ir_n, uint32_t dst_n) {
    (void)dst; (void)src; (void)src_n; (void)ir; (void)ir_n; (void)dst_n; return 0;
}

#endif
