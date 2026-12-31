/*
 * Mallow pkg/blur zero-SDK NVIDIA CUDA GPU dispatcher (dlopen("libcuda.so.1")).
 *
 * - Zero link-time -lcuda dependency; silently returns 0 (fallback to CPU SIMD)
 *   if no NVIDIA GPU/driver is available, if MALLOW_GPU=0, or CUDA_VISIBLE_DEVICES="".
 * - Loads the 2 Lean-4 PTX-certified (PTP1) kernels embedded in blur_ptx_embed.h:
 *     1. mw_gpu_blur_h_rgba_f32 (horizontal separable Gaussian blur, 128-bit v4)
 *     2. mw_gpu_blur_v_rgba_f32 (vertical separable Gaussian blur, 128-bit v4)
 * - Keeps framebuffers resident on GPU across H+V passes (single upload + single download).
 */
#define _GNU_SOURCE
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../include/mallow_blur.h"

#if defined(__linux__)
#include <dlfcn.h>
#include <pthread.h>
#include "blur_ptx_embed.h"

typedef int CUresult;
typedef int CUdevice;
typedef void *CUcontext;
typedef void *CUmodule;
typedef void *CUfunction;
typedef void *CUstream;
typedef uint64_t CUdeviceptr;

#define CUDA_SUCCESS 0
#define MW_BLUR_WG 256u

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
    CUmodule mod_h;
    CUmodule mod_v;
    CUfunction fn_h;
    CUfunction fn_v;

    CUdeviceptr d_a;
    CUdeviceptr d_b;
    size_t d_img_cap;
    CUdeviceptr d_w;
    size_t d_w_cap;

    char dev_name[256];
    int probed;
    int available;
} MwBlurGpu;

static pthread_mutex_t g_mu = PTHREAD_MUTEX_INITIALIZER;
static MwBlurGpu g_gpu;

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
    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_h, MW_PTX_BLUR_H, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_h, g_gpu.mod_h, "mw_gpu_blur_h_rgba_f32") != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_v, MW_PTX_BLUR_V, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_v, g_gpu.mod_v, "mw_gpu_blur_v_rgba_f32") != CUDA_SUCCESS) return 0;

    g_gpu.available = 1;
    return 1;
}

static int ensure_bufs_locked(size_t img_bytes, size_t w_bytes) {
    if (img_bytes > g_gpu.d_img_cap) {
        if (g_gpu.d_a) { g_gpu.cuMemFree(g_gpu.d_a); g_gpu.d_a = 0; }
        if (g_gpu.d_b) { g_gpu.cuMemFree(g_gpu.d_b); g_gpu.d_b = 0; }
        g_gpu.d_img_cap = 0;
        if (g_gpu.cuMemAlloc(&g_gpu.d_a, img_bytes) != CUDA_SUCCESS) return 0;
        if (g_gpu.cuMemAlloc(&g_gpu.d_b, img_bytes) != CUDA_SUCCESS) {
            g_gpu.cuMemFree(g_gpu.d_a);
            g_gpu.d_a = 0;
            return 0;
        }
        g_gpu.d_img_cap = img_bytes;
    }
    if (w_bytes > g_gpu.d_w_cap) {
        if (g_gpu.d_w) { g_gpu.cuMemFree(g_gpu.d_w); g_gpu.d_w = 0; }
        g_gpu.d_w_cap = 0;
        if (g_gpu.cuMemAlloc(&g_gpu.d_w, w_bytes) != CUDA_SUCCESS) return 0;
        g_gpu.d_w_cap = w_bytes;
    }
    /* Explicitly verify requires_align16 for all v4 buffers. */
    if ((g_gpu.d_a & 15ull) != 0 || (g_gpu.d_b & 15ull) != 0) return 0;
    return 1;
}

int mw_blur_gpu_available(void) {
    pthread_mutex_lock(&g_mu);
    int ok = gpu_init_locked();
    pthread_mutex_unlock(&g_mu);
    return ok;
}

const char *mw_blur_gpu_device_name(void) {
    pthread_mutex_lock(&g_mu);
    int ok = gpu_init_locked();
    const char *name = ok ? g_gpu.dev_name : "";
    pthread_mutex_unlock(&g_mu);
    return name;
}

int mw_blur_rgba_f32_gpu(float *dst, const float *src, const float *weights,
                         uint32_t width, uint32_t height, uint32_t radius, uint32_t clamp) {
    if (!dst || !src || !weights || width == 0 || height == 0) return 0;
    uint64_t n_floats = (uint64_t)width * (uint64_t)height * 4ull;
    if (n_floats > 0x3FFFFFFFull) return 0;
    size_t img_bytes = (size_t)n_floats * sizeof(float);
    uint64_t w_len = (uint64_t)radius + 1ull;
    size_t w_bytes = (size_t)w_len * sizeof(float);

    pthread_mutex_lock(&g_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    if (!ensure_bufs_locked(img_bytes, w_bytes)) { pthread_mutex_unlock(&g_mu); return 0; }

    int ok = 1;
    if (g_gpu.cuMemcpyHtoD(g_gpu.d_a, src, img_bytes) != CUDA_SUCCESS) ok = 0;
    if (ok && g_gpu.cuMemcpyHtoD(g_gpu.d_w, weights, w_bytes) != CUDA_SUCCESS) ok = 0;

    unsigned int gx = (width + MW_BLUR_WG - 1u) / MW_BLUR_WG;
    unsigned int gy = height;

    if (ok) {
        uint64_t dst_ptr = (uint64_t)g_gpu.d_b, src_ptr = (uint64_t)g_gpu.d_a;
        uint64_t w_ptr = (uint64_t)g_gpu.d_w;
        void *p_h[10] = {
            &dst_ptr, &n_floats, &src_ptr, &n_floats, &w_ptr, &w_len,
            &width, &height, &radius, &clamp
        };
        if (g_gpu.cuLaunchKernel(g_gpu.fn_h, gx, gy, 1, MW_BLUR_WG, 1, 1, 0, NULL, p_h, NULL) != CUDA_SUCCESS) {
            ok = 0;
        }
    }
    if (ok) {
        uint64_t dst_ptr = (uint64_t)g_gpu.d_a, src_ptr = (uint64_t)g_gpu.d_b;
        uint64_t w_ptr = (uint64_t)g_gpu.d_w;
        void *p_v[10] = {
            &dst_ptr, &n_floats, &src_ptr, &n_floats, &w_ptr, &w_len,
            &width, &height, &radius, &clamp
        };
        if (g_gpu.cuLaunchKernel(g_gpu.fn_v, gx, gy, 1, MW_BLUR_WG, 1, 1, 0, NULL, p_v, NULL) != CUDA_SUCCESS) {
            ok = 0;
        }
    }
    if (ok && g_gpu.cuMemcpyDtoH(dst, g_gpu.d_a, img_bytes) != CUDA_SUCCESS) ok = 0;
    pthread_mutex_unlock(&g_mu);
    return ok;
}

int mw_blur_h_rgba_f32_gpu(float *dst, const float *src, const float *weights,
                           uint32_t width, uint32_t height, uint32_t radius, uint32_t clamp) {
    if (!dst || !src || !weights || width == 0 || height == 0) return 0;
    uint64_t n_floats = (uint64_t)width * (uint64_t)height * 4ull;
    if (n_floats > 0x3FFFFFFFull) return 0;
    size_t img_bytes = (size_t)n_floats * sizeof(float);
    uint64_t w_len = (uint64_t)radius + 1ull;
    size_t w_bytes = (size_t)w_len * sizeof(float);

    pthread_mutex_lock(&g_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    if (!ensure_bufs_locked(img_bytes, w_bytes)) { pthread_mutex_unlock(&g_mu); return 0; }

    int ok = 1;
    if (g_gpu.cuMemcpyHtoD(g_gpu.d_a, src, img_bytes) != CUDA_SUCCESS) ok = 0;
    if (ok && g_gpu.cuMemcpyHtoD(g_gpu.d_w, weights, w_bytes) != CUDA_SUCCESS) ok = 0;
    if (ok) {
        unsigned int gx = (width + MW_BLUR_WG - 1u) / MW_BLUR_WG;
        uint64_t dst_ptr = (uint64_t)g_gpu.d_b, src_ptr = (uint64_t)g_gpu.d_a, w_ptr = (uint64_t)g_gpu.d_w;
        void *p[10] = { &dst_ptr, &n_floats, &src_ptr, &n_floats, &w_ptr, &w_len, &width, &height, &radius, &clamp };
        if (g_gpu.cuLaunchKernel(g_gpu.fn_h, gx, height, 1, MW_BLUR_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
    }
    if (ok && g_gpu.cuMemcpyDtoH(dst, g_gpu.d_b, img_bytes) != CUDA_SUCCESS) ok = 0;
    pthread_mutex_unlock(&g_mu);
    return ok;
}

int mw_blur_v_rgba_f32_gpu(float *dst, const float *src, const float *weights,
                           uint32_t width, uint32_t height, uint32_t radius, uint32_t clamp) {
    if (!dst || !src || !weights || width == 0 || height == 0) return 0;
    uint64_t n_floats = (uint64_t)width * (uint64_t)height * 4ull;
    if (n_floats > 0x3FFFFFFFull) return 0;
    size_t img_bytes = (size_t)n_floats * sizeof(float);
    uint64_t w_len = (uint64_t)radius + 1ull;
    size_t w_bytes = (size_t)w_len * sizeof(float);

    pthread_mutex_lock(&g_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    if (!ensure_bufs_locked(img_bytes, w_bytes)) { pthread_mutex_unlock(&g_mu); return 0; }

    int ok = 1;
    if (g_gpu.cuMemcpyHtoD(g_gpu.d_a, src, img_bytes) != CUDA_SUCCESS) ok = 0;
    if (ok && g_gpu.cuMemcpyHtoD(g_gpu.d_w, weights, w_bytes) != CUDA_SUCCESS) ok = 0;
    if (ok) {
        unsigned int gx = (width + MW_BLUR_WG - 1u) / MW_BLUR_WG;
        uint64_t dst_ptr = (uint64_t)g_gpu.d_b, src_ptr = (uint64_t)g_gpu.d_a, w_ptr = (uint64_t)g_gpu.d_w;
        void *p[10] = { &dst_ptr, &n_floats, &src_ptr, &n_floats, &w_ptr, &w_len, &width, &height, &radius, &clamp };
        if (g_gpu.cuLaunchKernel(g_gpu.fn_v, gx, height, 1, MW_BLUR_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
    }
    if (ok && g_gpu.cuMemcpyDtoH(dst, g_gpu.d_b, img_bytes) != CUDA_SUCCESS) ok = 0;
    pthread_mutex_unlock(&g_mu);
    return ok;
}

#else

int mw_blur_gpu_available(void) { return 0; }
const char *mw_blur_gpu_device_name(void) { return ""; }
int mw_blur_rgba_f32_gpu(float *dst, const float *src, const float *weights,
                         uint32_t width, uint32_t height, uint32_t radius, uint32_t clamp) {
    (void)dst; (void)src; (void)weights; (void)width; (void)height; (void)radius; (void)clamp;
    return 0;
}
int mw_blur_h_rgba_f32_gpu(float *dst, const float *src, const float *weights,
                           uint32_t width, uint32_t height, uint32_t radius, uint32_t clamp) {
    (void)dst; (void)src; (void)weights; (void)width; (void)height; (void)radius; (void)clamp;
    return 0;
}
int mw_blur_v_rgba_f32_gpu(float *dst, const float *src, const float *weights,
                           uint32_t width, uint32_t height, uint32_t radius, uint32_t clamp) {
    (void)dst; (void)src; (void)weights; (void)width; (void)height; (void)radius; (void)clamp;
    return 0;
}

#endif
