/*
 * Mallow pkg/cinema zero-SDK NVIDIA CUDA Resident-VRAM GPU dispatcher (dlopen("libcuda.so.1")).
 *
 * - Zero link-time -lcuda dependency; silently returns 0 (fallback to CPU SIMD)
 *   if no NVIDIA GPU/driver is available, if MALLOW_GPU=0, or CUDA_VISIBLE_DEVICES="".
 * - Loads all 7 Lean-4 PTX-certified (PTP1) kernels embedded in cinema_ptx_embed.h:
 *     1. mw_gpu_cinema_load_bgra_f32          (BGRA8 -> linear RGBA f32 via LUT)
 *     2. mw_gpu_cinema_glow_down4x4_f32       (4x4 highlight downsample + soft knee)
 *     3. mw_gpu_cinema_neg_glow_down4x4_f32   (4-tap bilinear linear plate highlight extract)
 *     4. mw_gpu_cinema_blur_h_rgba_f32        (separable horizontal Gaussian blur)
 *     5. mw_gpu_cinema_blur_v_rgba_f32        (separable vertical Gaussian blur)
 *     6. mw_gpu_cinema_grade_store_bgra_u32   (CA+ambient+bloom+hal+vignette+sRGB+grain+dither->BGRA8)
 *     7. mw_gpu_cinema_develop_agx_f32        (ambient+bloom+hal+vignette+OCIO AgX->display linear)
 * - Full framebuffers stay RESIDENT in RTX VRAM across all 6-7 passes (1 upload + 1 download!).
 */
#define _GNU_SOURCE
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../include/mallow_cinema.h"

#if defined(__linux__)
#include <dlfcn.h>
#include <pthread.h>
#include "cinema_ptx_embed.h"

typedef int CUresult;
typedef int CUdevice;
typedef void *CUcontext;
typedef void *CUmodule;
typedef void *CUfunction;
typedef void *CUstream;
typedef uint64_t CUdeviceptr;

#define CUDA_SUCCESS 0
#define MW_CINEMA_WG 256u
#define MW_CINEMA_MAX_RAD 375u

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
typedef CUresult (*fn_cuMemHostAlloc)(void **, size_t, unsigned int);
typedef CUresult (*fn_cuMemFreeHost)(void *);
typedef CUresult (*fn_cuMemcpyHtoD_v2)(CUdeviceptr, const void *, size_t);
typedef CUresult (*fn_cuMemcpyDtoH_v2)(void *, CUdeviceptr, size_t);
typedef CUresult (*fn_cuMemsetD8_v2)(CUdeviceptr, unsigned char, size_t);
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
    fn_cuMemHostAlloc cuMemHostAlloc;
    fn_cuMemFreeHost cuMemFreeHost;
    fn_cuMemcpyHtoD_v2 cuMemcpyHtoD;
    fn_cuMemcpyDtoH_v2 cuMemcpyDtoH;
    fn_cuMemsetD8_v2 cuMemsetD8;
    fn_cuLaunchKernel cuLaunchKernel;

    CUcontext ctx;
    CUmodule mod_load, mod_gdown, mod_nglow, mod_bh, mod_bv, mod_grade, mod_agx;
    CUfunction fn_load, fn_gdown, fn_nglow, fn_bh, fn_bv, fn_grade, fn_agx;

    /* Resident VRAM buffers (reused across frames -> zero per-frame alloc!) */
    CUdeviceptr d_bgra;
    size_t d_bgra_cap;
    CUdeviceptr d_src;
    CUdeviceptr d_dst;
    size_t d_rgba_cap;
    CUdeviceptr d_core;
    CUdeviceptr d_tail;
    CUdeviceptr d_qtmp;
    size_t d_q_cap;

    /* Small resident parameter & LUT buffers */
    CUdeviceptr d_lut;
    CUdeviceptr d_gparams;
    CUdeviceptr d_fparams;
    CUdeviceptr d_uparams;
    CUdeviceptr d_wcore;
    CUdeviceptr d_wtail;
    int lut_uploaded;

    /* Pinned host staging buffer for maximum PCIe HtoD / DtoH bandwidth */
    void *h_pinned;
    size_t h_pinned_cap;

    /* Cached Gaussian weights so repeated frames with same sigma skip HtoD */
    float cached_sigma_core;
    uint32_t cached_rad_core;
    float cached_sigma_tail;
    uint32_t cached_rad_tail;

    char dev_name[256];
    int probed;
    int available;
} MwCinemaGpu;

static pthread_mutex_t g_mu = PTHREAD_MUTEX_INITIALIZER;
static MwCinemaGpu g_gpu;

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
    LOAD_SYM(cuMemsetD8, "cuMemsetD8_v2");
    LOAD_SYM(cuLaunchKernel, "cuLaunchKernel");
#undef LOAD_SYM
    /* Optional pinned-host symbols (fall back gracefully to regular memcpy if absent) */
    {
        void *_p1 = dlsym(h, "cuMemHostAlloc");
        void *_p2 = dlsym(h, "cuMemFreeHost");
        if (_p1 && _p2) {
            memcpy(&g_gpu.cuMemHostAlloc, &_p1, sizeof(g_gpu.cuMemHostAlloc));
            memcpy(&g_gpu.cuMemFreeHost, &_p2, sizeof(g_gpu.cuMemFreeHost));
        }
    }

    if (g_gpu.cuInit(0) != CUDA_SUCCESS) return 0;
    int count = 0;
    if (g_gpu.cuDeviceGetCount(&count) != CUDA_SUCCESS || count <= 0) return 0;
    CUdevice dev = 0;
    if (g_gpu.cuDeviceGet(&dev, 0) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuDeviceGetName(g_gpu.dev_name, (int)sizeof(g_gpu.dev_name), dev) != CUDA_SUCCESS) {
        snprintf(g_gpu.dev_name, sizeof(g_gpu.dev_name), "NVIDIA CUDA GPU");
    }
    if (g_gpu.cuCtxCreate(&g_gpu.ctx, 0, dev) != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_load, MW_PTX_CINEMA_LOAD, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_load, g_gpu.mod_load, "mw_gpu_cinema_load_bgra_f32") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_gdown, MW_PTX_CINEMA_GLOW_DOWN, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_gdown, g_gpu.mod_gdown, "mw_gpu_cinema_glow_down4x4_f32") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_nglow, MW_PTX_CINEMA_NEG_GLOW, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_nglow, g_gpu.mod_nglow, "mw_gpu_cinema_neg_glow_down4x4_f32") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_bh, MW_PTX_CINEMA_BLUR_H, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_bh, g_gpu.mod_bh, "mw_gpu_cinema_blur_h_rgba_f32") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_bv, MW_PTX_CINEMA_BLUR_V, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_bv, g_gpu.mod_bv, "mw_gpu_cinema_blur_v_rgba_f32") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_grade, MW_PTX_CINEMA_GRADE_BGRA, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_grade, g_gpu.mod_grade, "mw_gpu_cinema_grade_store_bgra_u32") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_agx, MW_PTX_CINEMA_DEVELOP_AGX, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_agx, g_gpu.mod_agx, "mw_gpu_cinema_develop_agx_f32") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuMemAlloc(&g_gpu.d_lut, 256 * sizeof(float)) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuMemAlloc(&g_gpu.d_gparams, 16 * sizeof(float)) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuMemAlloc(&g_gpu.d_fparams, 16 * sizeof(float)) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuMemAlloc(&g_gpu.d_uparams, 4 * sizeof(uint32_t)) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuMemAlloc(&g_gpu.d_wcore, (MW_CINEMA_MAX_RAD + 1u) * sizeof(float)) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuMemAlloc(&g_gpu.d_wtail, (MW_CINEMA_MAX_RAD + 1u) * sizeof(float)) != CUDA_SUCCESS) return 0;

    g_gpu.cached_sigma_core = -1.0f;
    g_gpu.cached_sigma_tail = -1.0f;
    g_gpu.available = 1;
    return 1;
}

static int ensure_frame_bufs_locked(size_t bgra_bytes, size_t rgba_bytes, size_t q_bytes, int need_dst_rgba) {
    if (bgra_bytes > g_gpu.d_bgra_cap) {
        if (g_gpu.d_bgra) { g_gpu.cuMemFree(g_gpu.d_bgra); g_gpu.d_bgra = 0; }
        g_gpu.d_bgra_cap = 0;
        if (g_gpu.cuMemAlloc(&g_gpu.d_bgra, bgra_bytes) != CUDA_SUCCESS) return 0;
        g_gpu.d_bgra_cap = bgra_bytes;
    }
    if (rgba_bytes > g_gpu.d_rgba_cap) {
        if (g_gpu.d_src) { g_gpu.cuMemFree(g_gpu.d_src); g_gpu.d_src = 0; }
        if (g_gpu.d_dst) { g_gpu.cuMemFree(g_gpu.d_dst); g_gpu.d_dst = 0; }
        g_gpu.d_rgba_cap = 0;
        if (g_gpu.cuMemAlloc(&g_gpu.d_src, rgba_bytes) != CUDA_SUCCESS) return 0;
        if (g_gpu.cuMemAlloc(&g_gpu.d_dst, rgba_bytes) != CUDA_SUCCESS) {
            g_gpu.cuMemFree(g_gpu.d_src); g_gpu.d_src = 0; return 0;
        }
        g_gpu.d_rgba_cap = rgba_bytes;
    }
    (void)need_dst_rgba;
    if (q_bytes > g_gpu.d_q_cap) {
        if (g_gpu.d_core) { g_gpu.cuMemFree(g_gpu.d_core); g_gpu.d_core = 0; }
        if (g_gpu.d_tail) { g_gpu.cuMemFree(g_gpu.d_tail); g_gpu.d_tail = 0; }
        if (g_gpu.d_qtmp) { g_gpu.cuMemFree(g_gpu.d_qtmp); g_gpu.d_qtmp = 0; }
        g_gpu.d_q_cap = 0;
        if (g_gpu.cuMemAlloc(&g_gpu.d_core, q_bytes) != CUDA_SUCCESS) return 0;
        if (g_gpu.cuMemAlloc(&g_gpu.d_tail, q_bytes) != CUDA_SUCCESS) { g_gpu.cuMemFree(g_gpu.d_core); g_gpu.d_core = 0; return 0; }
        if (g_gpu.cuMemAlloc(&g_gpu.d_qtmp, q_bytes) != CUDA_SUCCESS) {
            g_gpu.cuMemFree(g_gpu.d_core); g_gpu.cuMemFree(g_gpu.d_tail); g_gpu.d_core = g_gpu.d_tail = 0; return 0;
        }
        g_gpu.cuMemsetD8(g_gpu.d_core, 0, q_bytes);
        g_gpu.cuMemsetD8(g_gpu.d_tail, 0, q_bytes);
        g_gpu.d_q_cap = q_bytes;
    }
    /* Explicit requires_align16 check on all v4 buffers! */
    if ((g_gpu.d_src & 15ull) != 0 || (g_gpu.d_dst & 15ull) != 0 ||
        (g_gpu.d_core & 15ull) != 0 || (g_gpu.d_tail & 15ull) != 0 ||
        (g_gpu.d_qtmp & 15ull) != 0 || (g_gpu.d_fparams & 15ull) != 0 ||
        (g_gpu.d_uparams & 15ull) != 0) {
        return 0;
    }
    size_t stage = rgba_bytes > bgra_bytes ? rgba_bytes : bgra_bytes;
    if (g_gpu.cuMemHostAlloc && stage > g_gpu.h_pinned_cap) {
        if (g_gpu.h_pinned) { g_gpu.cuMemFreeHost(g_gpu.h_pinned); g_gpu.h_pinned = NULL; }
        g_gpu.h_pinned_cap = 0;
        if (g_gpu.cuMemHostAlloc(&g_gpu.h_pinned, stage, 0) == CUDA_SUCCESS) {
            g_gpu.h_pinned_cap = stage;
        }
    }
    return 1;
}

static uint32_t build_gauss_weights(float sigma, float *out_w) {
    if (!(sigma > 0.0001f) || !isfinite(sigma)) {
        out_w[0] = 1.0f;
        return 0u;
    }
    if (sigma > 125.0f) sigma = 125.0f;
    uint32_t radius = (uint32_t)ceilf(3.0f * sigma);
    if (radius > MW_CINEMA_MAX_RAD) radius = MW_CINEMA_MAX_RAD;
    float mass = 0.0f;
    for (uint32_t i = 0; i <= radius; ++i) {
        float fi = (float)i;
        out_w[i] = expf(-0.5f * fi * fi / (sigma * sigma));
        mass += out_w[i] * (i ? 2.0f : 1.0f);
    }
    for (uint32_t i = 0; i <= radius; ++i) out_w[i] /= mass;
    return radius;
}

static int upload_gauss_weights_locked(float sigma, CUdeviceptr d_w, float *cached_sigma, uint32_t *cached_rad) {
    if (sigma == *cached_sigma) return 1;
    float w[MW_CINEMA_MAX_RAD + 1u];
    uint32_t rad = build_gauss_weights(sigma, w);
    if (g_gpu.cuMemcpyHtoD(d_w, w, (size_t)(rad + 1u) * sizeof(float)) != CUDA_SUCCESS) return 0;
    *cached_sigma = sigma;
    *cached_rad = rad;
    return 1;
}

int mw_cinema_gpu_available(void) {
    pthread_mutex_lock(&g_mu);
    int ok = gpu_init_locked();
    pthread_mutex_unlock(&g_mu);
    return ok;
}

const char *mw_cinema_gpu_device_name(void) {
    pthread_mutex_lock(&g_mu);
    int ok = gpu_init_locked();
    const char *name = ok ? g_gpu.dev_name : "";
    pthread_mutex_unlock(&g_mu);
    return name;
}

int mw_cinema_post_bgra_gpu(uint8_t *bgra_inout, const float *srgb_lut_256, const mw_cinema_post_cfg_t *cfg) {
    if (!bgra_inout || !srgb_lut_256 || !cfg || cfg->width == 0 || cfg->height == 0) return 0;
    uint32_t w = cfg->width, h = cfg->height;
    uint32_t qw = (w + 3u) / 4u, qh = (h + 3u) / 4u;
    uint64_t n_px = (uint64_t)w * (uint64_t)h;
    uint64_t n_rgba = n_px * 4ull;
    uint64_t q_rgba = (uint64_t)qw * (uint64_t)qh * 4ull;
    if (n_rgba > 0x3FFFFFFFull) return 0;

    size_t bgra_bytes = (size_t)n_px * 4u;
    size_t rgba_bytes = (size_t)n_rgba * sizeof(float);
    size_t q_bytes = (size_t)q_rgba * sizeof(float);

    pthread_mutex_lock(&g_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    if (!ensure_frame_bufs_locked(bgra_bytes, rgba_bytes, q_bytes, 0)) { pthread_mutex_unlock(&g_mu); return 0; }

    int ok = 1;
    if (!g_gpu.lut_uploaded) {
        if (g_gpu.cuMemcpyHtoD(g_gpu.d_lut, srgb_lut_256, 256 * sizeof(float)) != CUDA_SUCCESS) ok = 0;
        else g_gpu.lut_uploaded = 1;
    }

    /* 1. Single HtoD upload of BGRA8 frame (8.29 MB at 1080p) */
    if (ok) {
        const void *src_host = bgra_inout;
        if (g_gpu.h_pinned && bgra_bytes <= g_gpu.h_pinned_cap) {
            memcpy(g_gpu.h_pinned, bgra_inout, bgra_bytes);
            src_host = g_gpu.h_pinned;
        }
        if (g_gpu.cuMemcpyHtoD(g_gpu.d_bgra, src_host, bgra_bytes) != CUDA_SUCCESS) ok = 0;
    }

    unsigned int gx = (w + MW_CINEMA_WG - 1u) / MW_CINEMA_WG;
    unsigned int qgx = (qw + MW_CINEMA_WG - 1u) / MW_CINEMA_WG;
    uint64_t lut_len = 256ull;

    /* 2. Resident BGRA8 -> linear RGBA f32 unpack */
    if (ok) {
        uint64_t dp = (uint64_t)g_gpu.d_src, sp = (uint64_t)g_gpu.d_bgra, lp = (uint64_t)g_gpu.d_lut;
        void *p[8] = { &dp, &n_rgba, &sp, &n_px, &lp, &lut_len, &w, &h };
        if (g_gpu.cuLaunchKernel(g_gpu.fn_load, gx, h, 1, MW_CINEMA_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
    }

    /* 3. Resident quarter-res glow downsample + core blur H/V + tail blur H/V */
    if (ok && cfg->has_glow) {
        float floor_b = cfg->th - cfg->knee;
        float floor_all = (cfg->sep_hal && (cfg->hth - cfg->hknee) < floor_b)
                          ? (cfg->hth - cfg->hknee) : floor_b;
        float gp[8] = {
            cfg->th, cfg->knee, cfg->inv_4k,
            cfg->hth, cfg->hknee, cfg->inv_4hk,
            floor_b, floor_all
        };
        if (g_gpu.cuMemcpyHtoD(g_gpu.d_gparams, gp, sizeof(gp)) != CUDA_SUCCESS) ok = 0;
        if (ok && !upload_gauss_weights_locked(cfg->sigma_core, g_gpu.d_wcore,
                                               &g_gpu.cached_sigma_core, &g_gpu.cached_rad_core)) ok = 0;
        if (ok && !upload_gauss_weights_locked(cfg->sigma_tail, g_gpu.d_wtail,
                                               &g_gpu.cached_sigma_tail, &g_gpu.cached_rad_tail)) ok = 0;
        if (ok) {
            uint64_t dp = (uint64_t)g_gpu.d_core, sp = (uint64_t)g_gpu.d_src, pp = (uint64_t)g_gpu.d_gparams;
            uint64_t plen = 8ull;
            uint32_t sep = cfg->sep_hal;
            void *p[11] = { &dp, &q_rgba, &sp, &n_rgba, &pp, &plen, &w, &h, &qw, &qh, &sep };
            if (g_gpu.cuLaunchKernel(g_gpu.fn_gdown, qgx, qh, 1, MW_CINEMA_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
        }
        uint32_t clamp = 1u;
        if (ok) {
            uint32_t r = g_gpu.cached_rad_core;
            uint64_t wl = (uint64_t)r + 1ull;
            uint64_t dp = (uint64_t)g_gpu.d_qtmp, sp = (uint64_t)g_gpu.d_core, wp = (uint64_t)g_gpu.d_wcore;
            void *p[10] = { &dp, &q_rgba, &sp, &q_rgba, &wp, &wl, &qw, &qh, &r, &clamp };
            if (g_gpu.cuLaunchKernel(g_gpu.fn_bh, qgx, qh, 1, MW_CINEMA_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
        }
        if (ok) {
            uint32_t r = g_gpu.cached_rad_core;
            uint64_t wl = (uint64_t)r + 1ull;
            uint64_t dp = (uint64_t)g_gpu.d_core, sp = (uint64_t)g_gpu.d_qtmp, wp = (uint64_t)g_gpu.d_wcore;
            void *p[10] = { &dp, &q_rgba, &sp, &q_rgba, &wp, &wl, &qw, &qh, &r, &clamp };
            if (g_gpu.cuLaunchKernel(g_gpu.fn_bv, qgx, qh, 1, MW_CINEMA_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
        }
        /* Tail blurs directly from already-blurred core -> qtmp -> tail (zero DtoD copy!) */
        if (ok) {
            uint32_t r = g_gpu.cached_rad_tail;
            uint64_t wl = (uint64_t)r + 1ull;
            uint64_t dp = (uint64_t)g_gpu.d_qtmp, sp = (uint64_t)g_gpu.d_core, wp = (uint64_t)g_gpu.d_wtail;
            void *p[10] = { &dp, &q_rgba, &sp, &q_rgba, &wp, &wl, &qw, &qh, &r, &clamp };
            if (g_gpu.cuLaunchKernel(g_gpu.fn_bh, qgx, qh, 1, MW_CINEMA_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
        }
        if (ok) {
            uint32_t r = g_gpu.cached_rad_tail;
            uint64_t wl = (uint64_t)r + 1ull;
            uint64_t dp = (uint64_t)g_gpu.d_tail, sp = (uint64_t)g_gpu.d_qtmp, wp = (uint64_t)g_gpu.d_wtail;
            void *p[10] = { &dp, &q_rgba, &sp, &q_rgba, &wp, &wl, &qw, &qh, &r, &clamp };
            if (g_gpu.cuLaunchKernel(g_gpu.fn_bv, qgx, qh, 1, MW_CINEMA_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
        }
    }

    /* 4. Resident fused CinemaGrade + sRGB + grain + dither -> BGRA8 */
    if (ok) {
        float inv_w = 1.0f / (float)w, inv_h = 1.0f / (float)h;
        float aspect = (float)w / (float)h;
        float r2_scale = 4.0f / (aspect * aspect + 1.0f);
        float fp[16] = {
            inv_w, inv_h, aspect, r2_scale,
            cfg->falloff, cfg->has_glow ? cfg->bloom : 0.0f,
            cfg->has_glow ? cfg->halation : 0.0f, cfg->ca,
            cfg->amb_u, cfg->amb_v, cfg->inv_r2,
            cfg->amb_r, cfg->amb_g, cfg->amb_b,
            cfg->grain_amt, cfg->sep_hal ? 1.0f : 0.0f
        };
        uint32_t up[4] = { cfg->grain_a, cfg->grain_b, 0u, 0u };
        if (g_gpu.cuMemcpyHtoD(g_gpu.d_fparams, fp, sizeof(fp)) != CUDA_SUCCESS) ok = 0;
        if (ok && g_gpu.cuMemcpyHtoD(g_gpu.d_uparams, up, sizeof(up)) != CUDA_SUCCESS) ok = 0;
        if (ok) {
            uint64_t dp = (uint64_t)g_gpu.d_bgra, sp = (uint64_t)g_gpu.d_src;
            uint64_t cp = (uint64_t)g_gpu.d_core, tp = (uint64_t)g_gpu.d_tail;
            uint64_t fpp = (uint64_t)g_gpu.d_fparams, upp = (uint64_t)g_gpu.d_uparams;
            uint64_t fplen = 16ull, uplen = 4ull;
            void *p[16] = {
                &dp, &n_px, &sp, &n_rgba, &cp, &q_rgba, &tp, &q_rgba,
                &fpp, &fplen, &upp, &uplen, &w, &h, &qw, &qh
            };
            if (g_gpu.cuLaunchKernel(g_gpu.fn_grade, gx, h, 1, MW_CINEMA_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
        }
    }

    /* 5. Single DtoH download of graded BGRA8 frame */
    if (ok) {
        if (g_gpu.h_pinned && bgra_bytes <= g_gpu.h_pinned_cap) {
            if (g_gpu.cuMemcpyDtoH(g_gpu.h_pinned, g_gpu.d_bgra, bgra_bytes) != CUDA_SUCCESS) ok = 0;
            else memcpy(bgra_inout, g_gpu.h_pinned, bgra_bytes);
        } else {
            if (g_gpu.cuMemcpyDtoH(bgra_inout, g_gpu.d_bgra, bgra_bytes) != CUDA_SUCCESS) ok = 0;
        }
    }

    pthread_mutex_unlock(&g_mu);
    return ok;
}

int mw_cinema_develop_plate_gpu(float *dst_rgba, const float *src_rgba, const mw_cinema_develop_cfg_t *cfg) {
    if (!dst_rgba || !src_rgba || !cfg || cfg->width == 0 || cfg->height == 0) return 0;
    uint32_t w = cfg->width, h = cfg->height;
    uint32_t qw = (w + 3u) / 4u, qh = (h + 3u) / 4u;
    uint64_t n_rgba = (uint64_t)w * (uint64_t)h * 4ull;
    uint64_t q_rgba = (uint64_t)qw * (uint64_t)qh * 4ull;
    if (n_rgba > 0x3FFFFFFFull) return 0;

    size_t rgba_bytes = (size_t)n_rgba * sizeof(float);
    size_t q_bytes = (size_t)q_rgba * sizeof(float);

    pthread_mutex_lock(&g_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    if (!ensure_frame_bufs_locked(0, rgba_bytes, q_bytes, 1)) { pthread_mutex_unlock(&g_mu); return 0; }

    int ok = 1;
    /* 1. Single HtoD upload of linear RGBA f32 plate */
    {
        const void *src_host = src_rgba;
        if (g_gpu.h_pinned && rgba_bytes <= g_gpu.h_pinned_cap) {
            memcpy(g_gpu.h_pinned, src_rgba, rgba_bytes);
            src_host = g_gpu.h_pinned;
        }
        if (g_gpu.cuMemcpyHtoD(g_gpu.d_src, src_host, rgba_bytes) != CUDA_SUCCESS) ok = 0;
    }

    unsigned int gx = (w + MW_CINEMA_WG - 1u) / MW_CINEMA_WG;
    unsigned int qgx = (qw + MW_CINEMA_WG - 1u) / MW_CINEMA_WG;

    /* 2. Resident quarter-res glow + core/tail Gaussian blurs */
    if (ok && cfg->has_glow) {
        float gp[8] = {
            cfg->th, cfg->knee, cfg->inv_4k,
            cfg->hth, cfg->hknee, cfg->inv_4hk,
            1.0f, cfg->sep_hal ? 1.0f : 0.0f
        };
        if (g_gpu.cuMemcpyHtoD(g_gpu.d_gparams, gp, sizeof(gp)) != CUDA_SUCCESS) ok = 0;
        if (ok && !upload_gauss_weights_locked(cfg->sigma_core, g_gpu.d_wcore,
                                               &g_gpu.cached_sigma_core, &g_gpu.cached_rad_core)) ok = 0;
        if (ok && !upload_gauss_weights_locked(cfg->sigma_tail, g_gpu.d_wtail,
                                               &g_gpu.cached_sigma_tail, &g_gpu.cached_rad_tail)) ok = 0;
        if (ok) {
            uint64_t dp = (uint64_t)g_gpu.d_core, sp = (uint64_t)g_gpu.d_src, pp = (uint64_t)g_gpu.d_gparams;
            uint64_t plen = 8ull;
            uint32_t sep = cfg->sep_hal;
            void *p[11] = { &dp, &q_rgba, &sp, &n_rgba, &pp, &plen, &w, &h, &qw, &qh, &sep };
            if (g_gpu.cuLaunchKernel(g_gpu.fn_nglow, qgx, qh, 1, MW_CINEMA_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
        }
        uint32_t clamp = 1u;
        if (ok) {
            uint32_t r = g_gpu.cached_rad_core;
            uint64_t wl = (uint64_t)r + 1ull;
            uint64_t dp = (uint64_t)g_gpu.d_qtmp, sp = (uint64_t)g_gpu.d_core, wp = (uint64_t)g_gpu.d_wcore;
            void *p[10] = { &dp, &q_rgba, &sp, &q_rgba, &wp, &wl, &qw, &qh, &r, &clamp };
            if (g_gpu.cuLaunchKernel(g_gpu.fn_bh, qgx, qh, 1, MW_CINEMA_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
        }
        if (ok) {
            uint32_t r = g_gpu.cached_rad_core;
            uint64_t wl = (uint64_t)r + 1ull;
            uint64_t dp = (uint64_t)g_gpu.d_core, sp = (uint64_t)g_gpu.d_qtmp, wp = (uint64_t)g_gpu.d_wcore;
            void *p[10] = { &dp, &q_rgba, &sp, &q_rgba, &wp, &wl, &qw, &qh, &r, &clamp };
            if (g_gpu.cuLaunchKernel(g_gpu.fn_bv, qgx, qh, 1, MW_CINEMA_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
        }
        if (ok) {
            uint32_t r = g_gpu.cached_rad_tail;
            uint64_t wl = (uint64_t)r + 1ull;
            uint64_t dp = (uint64_t)g_gpu.d_qtmp, sp = (uint64_t)g_gpu.d_core, wp = (uint64_t)g_gpu.d_wtail;
            void *p[10] = { &dp, &q_rgba, &sp, &q_rgba, &wp, &wl, &qw, &qh, &r, &clamp };
            if (g_gpu.cuLaunchKernel(g_gpu.fn_bh, qgx, qh, 1, MW_CINEMA_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
        }
        if (ok) {
            uint32_t r = g_gpu.cached_rad_tail;
            uint64_t wl = (uint64_t)r + 1ull;
            uint64_t dp = (uint64_t)g_gpu.d_tail, sp = (uint64_t)g_gpu.d_qtmp, wp = (uint64_t)g_gpu.d_wtail;
            void *p[10] = { &dp, &q_rgba, &sp, &q_rgba, &wp, &wl, &qw, &qh, &r, &clamp };
            if (g_gpu.cuLaunchKernel(g_gpu.fn_bv, qgx, qh, 1, MW_CINEMA_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
        }
    }

    /* 3. Resident OCIO AgX develop pass */
    if (ok) {
        float inv_w = 1.0f / (float)w, inv_h = 1.0f / (float)h;
        float aspect = (float)w / (float)h;
        float r2_scale = 4.0f / (aspect * aspect + 1.0f);
        float fp[16] = {
            inv_w, inv_h, aspect, r2_scale,
            cfg->falloff, cfg->contrast,
            cfg->has_glow ? cfg->bloom : 0.0f,
            cfg->has_glow ? cfg->halation : 0.0f,
            cfg->amb_u, cfg->amb_v, cfg->inv_r2,
            cfg->amb_r, cfg->amb_g, cfg->amb_b,
            cfg->sep_hal ? 1.0f : 0.0f,
            cfg->has_glow ? 1.0f : 0.0f
        };
        if (g_gpu.cuMemcpyHtoD(g_gpu.d_fparams, fp, sizeof(fp)) != CUDA_SUCCESS) ok = 0;
        if (ok) {
            uint64_t dp = (uint64_t)g_gpu.d_dst, sp = (uint64_t)g_gpu.d_src;
            uint64_t cp = (uint64_t)g_gpu.d_core, tp = (uint64_t)g_gpu.d_tail;
            uint64_t fpp = (uint64_t)g_gpu.d_fparams, fplen = 16ull;
            void *p[14] = {
                &dp, &n_rgba, &sp, &n_rgba, &cp, &q_rgba, &tp, &q_rgba,
                &fpp, &fplen, &w, &h, &qw, &qh
            };
            if (g_gpu.cuLaunchKernel(g_gpu.fn_agx, gx, h, 1, MW_CINEMA_WG, 1, 1, 0, NULL, p, NULL) != CUDA_SUCCESS) ok = 0;
        }
    }

    /* 4. Single DtoH download of developed RGBA f32 plate */
    if (ok) {
        if (g_gpu.h_pinned && rgba_bytes <= g_gpu.h_pinned_cap) {
            if (g_gpu.cuMemcpyDtoH(g_gpu.h_pinned, g_gpu.d_dst, rgba_bytes) != CUDA_SUCCESS) ok = 0;
            else memcpy(dst_rgba, g_gpu.h_pinned, rgba_bytes);
        } else {
            if (g_gpu.cuMemcpyDtoH(dst_rgba, g_gpu.d_dst, rgba_bytes) != CUDA_SUCCESS) ok = 0;
        }
    }

    pthread_mutex_unlock(&g_mu);
    return ok;
}

#else

int mw_cinema_gpu_available(void) { return 0; }
const char *mw_cinema_gpu_device_name(void) { return ""; }
int mw_cinema_post_bgra_gpu(uint8_t *bgra_inout, const float *srgb_lut_256, const mw_cinema_post_cfg_t *cfg) {
    (void)bgra_inout; (void)srgb_lut_256; (void)cfg; return 0;
}
int mw_cinema_develop_plate_gpu(float *dst_rgba, const float *src_rgba, const mw_cinema_develop_cfg_t *cfg) {
    (void)dst_rgba; (void)src_rgba; (void)cfg; return 0;
}

#endif
