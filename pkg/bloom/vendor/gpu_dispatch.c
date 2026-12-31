/*
 * Mallow pkg/bloom zero-SDK NVIDIA CUDA GPU dispatcher (dlopen("libcuda.so.1")).
 *
 * - Zero link-time -lcuda dependency; silently returns 0 (fallback to CPU SIMD)
 *   if no NVIDIA GPU/driver is available, if MALLOW_GPU=0, or CUDA_VISIBLE_DEVICES="".
 * - Loads all 5 Lean-4 PTX-certified (PTP1) kernels embedded in bloom_ptx_embed.h:
 *     1. mw_gpu_bloom_psf_h_b8_f32
 *     2. mw_gpu_bloom_psf_v_b8_f32
 *     3. mw_gpu_bloom_psf_reduce_v_b9_f32
 *     4. mw_gpu_bloom_blend_lerp_rgba_f32
 *     5. mw_gpu_bloom_expand_tap13_f32
 */
#define _GNU_SOURCE
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../include/mallow_bloom.h"

#if defined(__linux__)
#include <dlfcn.h>
#include <pthread.h>
#include "bloom_ptx_embed.h"

typedef int CUresult;
typedef int CUdevice;
typedef void *CUcontext;
typedef void *CUmodule;
typedef void *CUfunction;
typedef void *CUstream;
typedef uint64_t CUdeviceptr;

#define CUDA_SUCCESS 0
#define MW_BLOOM_WG 256u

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
    CUmodule mod_h, mod_v, mod_red, mod_blend, mod_exp;
    CUfunction fn_h, fn_v, fn_red, fn_blend, fn_exp;

    CUdeviceptr d_a, d_b;
    size_t d_cap;

    char dev_name[256];
    int probed;
    int available;
} MwBloomGpu;

static pthread_mutex_t g_mu = PTHREAD_MUTEX_INITIALIZER;
static MwBloomGpu g_gpu;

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

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_h, MW_PTX_BLOOM_PSF_H, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_h, g_gpu.mod_h, "mw_gpu_bloom_psf_h_b8_f32") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_v, MW_PTX_BLOOM_PSF_V, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_v, g_gpu.mod_v, "mw_gpu_bloom_psf_v_b8_f32") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_red, MW_PTX_BLOOM_REDUCE_V, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_red, g_gpu.mod_red, "mw_gpu_bloom_psf_reduce_v_b9_f32") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_blend, MW_PTX_BLOOM_BLEND, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_blend, g_gpu.mod_blend, "mw_gpu_bloom_blend_lerp_rgba_f32") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_exp, MW_PTX_BLOOM_EXPAND13, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_exp, g_gpu.mod_exp, "mw_gpu_bloom_expand_tap13_f32") != CUDA_SUCCESS) return 0;

    g_gpu.available = 1;
    return 1;
}

static int ensure_bufs_locked(size_t bytes) {
    if (bytes > g_gpu.d_cap) {
        if (g_gpu.d_a) { g_gpu.cuMemFree(g_gpu.d_a); g_gpu.d_a = 0; }
        if (g_gpu.d_b) { g_gpu.cuMemFree(g_gpu.d_b); g_gpu.d_b = 0; }
        g_gpu.d_cap = 0;
        if (g_gpu.cuMemAlloc(&g_gpu.d_a, bytes) != CUDA_SUCCESS) return 0;
        if (g_gpu.cuMemAlloc(&g_gpu.d_b, bytes) != CUDA_SUCCESS) {
            g_gpu.cuMemFree(g_gpu.d_a);
            g_gpu.d_a = 0;
            return 0;
        }
        g_gpu.d_cap = bytes;
    }
    if ((g_gpu.d_a & 15ull) != 0 || (g_gpu.d_b & 15ull) != 0) return 0;
    return 1;
}

int mw_bloom_gpu_available(void) {
    pthread_mutex_lock(&g_mu);
    int ok = gpu_init_locked();
    pthread_mutex_unlock(&g_mu);
    return ok;
}

const char *mw_bloom_gpu_device_name(void) {
    pthread_mutex_lock(&g_mu);
    int ok = gpu_init_locked();
    const char *name = ok ? g_gpu.dev_name : "";
    pthread_mutex_unlock(&g_mu);
    return name;
}

int mw_bloom_psf_b8_rgba_f32_gpu(float *dst, const float *src, uint32_t width, uint32_t height) {
    if (!dst || !src || width < 9 || height < 9) return 0;
    uint64_t n_floats = (uint64_t)width * (uint64_t)height * 4ull;
    if (n_floats > 0x3FFFFFFFull) return 0;
    size_t bytes = (size_t)n_floats * sizeof(float);

    pthread_mutex_lock(&g_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    if (!ensure_bufs_locked(bytes)) { pthread_mutex_unlock(&g_mu); return 0; }

    int ok = (g_gpu.cuMemcpyHtoD(g_gpu.d_a, src, bytes) == CUDA_SUCCESS);
    unsigned int gx = (width + MW_BLOOM_WG - 1u) / MW_BLOOM_WG;
    if (ok) {
        uint64_t dp = (uint64_t)g_gpu.d_b, sp = (uint64_t)g_gpu.d_a;
        void *p[6] = { &dp, &n_floats, &sp, &n_floats, &width, &height };
        if (g_gpu.cuLaunchKernel(g_gpu.fn_h, gx, height, 1, MW_BLOOM_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
    }
    if (ok) {
        uint64_t dp = (uint64_t)g_gpu.d_a, sp = (uint64_t)g_gpu.d_b;
        void *p[6] = { &dp, &n_floats, &sp, &n_floats, &width, &height };
        if (g_gpu.cuLaunchKernel(g_gpu.fn_v, gx, height, 1, MW_BLOOM_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
    }
    if (ok && g_gpu.cuMemcpyDtoH(dst, g_gpu.d_a, bytes) != CUDA_SUCCESS) ok = 0;
    pthread_mutex_unlock(&g_mu);
    return ok;
}

int mw_bloom_psf_reduce_v_b9_rgba_f32_gpu(float *dst, const float *src,
                                          uint32_t width, uint32_t src_h, uint32_t dst_h) {
    if (!dst || !src || width == 0 || src_h < 10 || dst_h == 0) return 0;
    uint64_t src_f = (uint64_t)width * (uint64_t)src_h * 4ull;
    uint64_t dst_f = (uint64_t)width * (uint64_t)dst_h * 4ull;
    size_t max_bytes = (size_t)(src_f > dst_f ? src_f : dst_f) * sizeof(float);

    pthread_mutex_lock(&g_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    if (!ensure_bufs_locked(max_bytes)) { pthread_mutex_unlock(&g_mu); return 0; }

    int ok = (g_gpu.cuMemcpyHtoD(g_gpu.d_a, src, (size_t)src_f * sizeof(float)) == CUDA_SUCCESS);
    if (ok) {
        unsigned int gx = (width + MW_BLOOM_WG - 1u) / MW_BLOOM_WG;
        uint64_t dp = (uint64_t)g_gpu.d_b, sp = (uint64_t)g_gpu.d_a;
        void *p[7] = { &dp, &dst_f, &sp, &src_f, &width, &src_h, &dst_h };
        if (g_gpu.cuLaunchKernel(g_gpu.fn_red, gx, dst_h, 1, MW_BLOOM_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
    }
    if (ok && g_gpu.cuMemcpyDtoH(dst, g_gpu.d_b, (size_t)dst_f * sizeof(float)) != CUDA_SUCCESS) ok = 0;
    pthread_mutex_unlock(&g_mu);
    return ok;
}

int mw_bloom_blend_lerp_rgba_f32_gpu(float *dst, const float *src, uint32_t num_px, float k_rgb, float k_a) {
    if (!dst || !src || num_px == 0) return 0;
    uint64_t n_floats = (uint64_t)num_px * 4ull;
    size_t bytes = (size_t)n_floats * sizeof(float);

    pthread_mutex_lock(&g_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    if (!ensure_bufs_locked(bytes)) { pthread_mutex_unlock(&g_mu); return 0; }

    int ok = (g_gpu.cuMemcpyHtoD(g_gpu.d_a, dst, bytes) == CUDA_SUCCESS);
    if (ok && g_gpu.cuMemcpyHtoD(g_gpu.d_b, src, bytes) != CUDA_SUCCESS) ok = 0;
    if (ok) {
        unsigned int gx = (num_px + MW_BLOOM_WG - 1u) / MW_BLOOM_WG;
        uint64_t dp = (uint64_t)g_gpu.d_a, sp = (uint64_t)g_gpu.d_b;
        void *p[7] = { &dp, &n_floats, &sp, &n_floats, &num_px, &k_rgb, &k_a };
        if (g_gpu.cuLaunchKernel(g_gpu.fn_blend, gx, 1, 1, MW_BLOOM_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
    }
    if (ok && g_gpu.cuMemcpyDtoH(dst, g_gpu.d_a, bytes) != CUDA_SUCCESS) ok = 0;
    pthread_mutex_unlock(&g_mu);
    return ok;
}

int mw_bloom_expand_tap13_rgba_f32_gpu(float *dst, const float *src,
                                       uint32_t src_w, uint32_t src_h, float k_rgb, float k_a) {
    /* The kernel writes nothing for an image under 5 pixels, and indexes with u32. */
    if (!dst || !src || src_w < 5 || src_h < 5) return 0;
    if ((uint64_t)src_w * (uint64_t)src_h > 0x3FFFFFFFull / 16u) return 0;
    uint32_t dst_w = src_w * 2u;
    uint32_t dst_h = src_h * 2u;
    uint64_t src_f = (uint64_t)src_w * (uint64_t)src_h * 4ull;
    uint64_t dst_f = (uint64_t)dst_w * (uint64_t)dst_h * 4ull;
    size_t max_bytes = (size_t)dst_f * sizeof(float);

    pthread_mutex_lock(&g_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    if (!ensure_bufs_locked(max_bytes)) { pthread_mutex_unlock(&g_mu); return 0; }

    int ok = (g_gpu.cuMemcpyHtoD(g_gpu.d_a, dst, (size_t)dst_f * sizeof(float)) == CUDA_SUCCESS);
    if (ok && g_gpu.cuMemcpyHtoD(g_gpu.d_b, src, (size_t)src_f * sizeof(float)) != CUDA_SUCCESS) ok = 0;
    if (ok) {
        unsigned int gx = (dst_w + MW_BLOOM_WG - 1u) / MW_BLOOM_WG;
        uint64_t dp = (uint64_t)g_gpu.d_a, sp = (uint64_t)g_gpu.d_b;
        void *p[8] = { &dp, &dst_f, &sp, &src_f, &src_w, &src_h, &k_rgb, &k_a };
        if (g_gpu.cuLaunchKernel(g_gpu.fn_exp, gx, dst_h, 1, MW_BLOOM_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
    }
    if (ok && g_gpu.cuMemcpyDtoH(dst, g_gpu.d_a, (size_t)dst_f * sizeof(float)) != CUDA_SUCCESS) ok = 0;
    pthread_mutex_unlock(&g_mu);
    return ok;
}

#else

int mw_bloom_gpu_available(void) { return 0; }
const char *mw_bloom_gpu_device_name(void) { return ""; }
int mw_bloom_psf_b8_rgba_f32_gpu(float *dst, const float *src, uint32_t width, uint32_t height) {
    (void)dst; (void)src; (void)width; (void)height; return 0;
}
int mw_bloom_psf_reduce_v_b9_rgba_f32_gpu(float *dst, const float *src, uint32_t width, uint32_t src_h, uint32_t dst_h) {
    (void)dst; (void)src; (void)width; (void)src_h; (void)dst_h; return 0;
}
int mw_bloom_blend_lerp_rgba_f32_gpu(float *dst, const float *src, uint32_t num_px, float k_rgb, float k_a) {
    (void)dst; (void)src; (void)num_px; (void)k_rgb; (void)k_a; return 0;
}
int mw_bloom_expand_tap13_rgba_f32_gpu(float *dst, const float *src, uint32_t src_w, uint32_t src_h, float k_rgb, float k_a) {
    (void)dst; (void)src; (void)src_w; (void)src_h; (void)k_rgb; (void)k_a; return 0;
}

#endif
