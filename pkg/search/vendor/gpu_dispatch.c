/*
 * Mallow pkg/search zero-SDK NVIDIA CUDA GPU dispatcher (dlopen("libcuda.so.1")).
 *
 * - Zero link-time -lcuda dependency; silently degrades to CPU SIMD if no NVIDIA
 *   GPU / driver is available, if MALLOW_GPU=0, or if CUDA_VISIBLE_DEVICES="".
 * - Loads the 3 Lean-4 PTX-certified (PTP1) kernels embedded in search_ptx_embed.h:
 *     1. mw_gpu_count_byte_u32x4      (128-bit streaming byte counter)
 *     2. mw_gpu_find_first_byte_u32x4 (128-bit streaming memchr)
 *     3. mw_gpu_filter_prefix_u32x4   (128-bit streaming 1..4B literal prefix filter)
 * - Thread-safe via pthread_mutex_t; supports both one-shot calls and explicit
 *   resident-VRAM multi-query handles (`mw_gpu_haystack_*`).
 */
#define _GNU_SOURCE
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../include/mallow_search.h"

#if defined(__linux__)
#include <dlfcn.h>
#include <pthread.h>
#include "search_ptx_embed.h"

typedef int CUresult;
typedef int CUdevice;
typedef void *CUcontext;
typedef void *CUmodule;
typedef void *CUfunction;
typedef void *CUstream;
typedef uint64_t CUdeviceptr;

#define CUDA_SUCCESS 0
#define MW_GPU_NOT_FOUND 0xFFFFFFFFu
#define MW_GPU_WG_SIZE 256u
#define MW_GPU_BLOCK_BYTES 4096u /* 256 threads * 16 B/thread */
#define MW_GPU_MAX_BYTES (1024ull * 1024ull * 1024ull) /* 1 GiB u32-offset safe cap */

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
typedef CUresult (*fn_cuMemsetD8_v2)(CUdeviceptr, unsigned char, size_t);
typedef CUresult (*fn_cuStreamSynchronize)(CUstream);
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
    fn_cuMemsetD8_v2 cuMemsetD8;
    fn_cuStreamSynchronize cuStreamSynchronize;
    fn_cuLaunchKernel cuLaunchKernel;

    CUcontext ctx;
    CUmodule mod_count;
    CUmodule mod_memchr;
    CUmodule mod_filter;
    CUfunction fn_count;
    CUfunction fn_memchr;
    CUfunction fn_filter;

    /* Reusable scratch buffers for zero-alloc one-shot calls */
    CUdeviceptr d_hay;
    size_t d_hay_cap;
    CUdeviceptr d_out;
    size_t d_out_cap;
    CUdeviceptr d_cfg0;
    CUdeviceptr d_cfg1;
    uint32_t *h_out;
    size_t h_out_cap;

    char dev_name[256];
    int probed;    /* 0 = unprobed, 1 = probed */
    int available; /* 1 if ready */
} MwGpuState;

static pthread_mutex_t g_gpu_mu = PTHREAD_MUTEX_INITIALIZER;
static MwGpuState g_gpu;

static int gpu_env_disabled(void) {
    const char *mg = getenv("MALLOW_GPU");
    if (mg && strcmp(mg, "0") == 0) {
        return 1;
    }
    const char *cvd = getenv("CUDA_VISIBLE_DEVICES");
    if (cvd && (cvd[0] == '\0' || strcmp(cvd, "-1") == 0 || strcmp(cvd, "NoDevFiles") == 0)) {
        return 1;
    }
    return 0;
}

static int gpu_init_locked(void) {
    if (gpu_env_disabled()) {
        return 0;
    }
    if (g_gpu.probed) {
        return g_gpu.available;
    }
    g_gpu.probed = 1;
    g_gpu.available = 0;

    const char *cands[3] = { "libcuda.so.1", "/usr/lib/libcuda.so.1", "/usr/lib64/libcuda.so.1" };
    void *h = NULL;
    for (int i = 0; i < 3; ++i) {
        h = dlopen(cands[i], RTLD_LAZY | RTLD_LOCAL);
        if (h) break;
    }
    if (!h) {
        return 0;
    }
    g_gpu.dl = h;

#define LOAD_SYM(field, fnty, sym) do { \
    void *_p = dlsym(h, sym); \
    if (!_p) return 0; \
    memcpy(&g_gpu.field, &_p, sizeof(g_gpu.field)); \
} while (0)
    LOAD_SYM(cuInit, fn_cuInit, "cuInit");
    LOAD_SYM(cuDeviceGetCount, fn_cuDeviceGetCount, "cuDeviceGetCount");
    LOAD_SYM(cuDeviceGet, fn_cuDeviceGet, "cuDeviceGet");
    LOAD_SYM(cuDeviceGetName, fn_cuDeviceGetName, "cuDeviceGetName");
    LOAD_SYM(cuCtxCreate, fn_cuCtxCreate_v2, "cuCtxCreate_v2");
    LOAD_SYM(cuCtxSetCurrent, fn_cuCtxSetCurrent, "cuCtxSetCurrent");
    LOAD_SYM(cuModuleLoadDataEx, fn_cuModuleLoadDataEx, "cuModuleLoadDataEx");
    LOAD_SYM(cuModuleGetFunction, fn_cuModuleGetFunction, "cuModuleGetFunction");
    LOAD_SYM(cuMemAlloc, fn_cuMemAlloc_v2, "cuMemAlloc_v2");
    LOAD_SYM(cuMemFree, fn_cuMemFree_v2, "cuMemFree_v2");
    LOAD_SYM(cuMemcpyHtoD, fn_cuMemcpyHtoD_v2, "cuMemcpyHtoD_v2");
    LOAD_SYM(cuMemcpyDtoH, fn_cuMemcpyDtoH_v2, "cuMemcpyDtoH_v2");
    LOAD_SYM(cuMemsetD8, fn_cuMemsetD8_v2, "cuMemsetD8_v2");
    LOAD_SYM(cuStreamSynchronize, fn_cuStreamSynchronize, "cuStreamSynchronize");
    LOAD_SYM(cuLaunchKernel, fn_cuLaunchKernel, "cuLaunchKernel");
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

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_count, MW_PTX_COUNT_BYTE, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_count, g_gpu.mod_count, "mw_gpu_count_byte_u32x4") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_memchr, MW_PTX_MEMCHR, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_memchr, g_gpu.mod_memchr, "mw_gpu_find_first_byte_u32x4") != CUDA_SUCCESS) return 0;

    if (g_gpu.cuModuleLoadDataEx(&g_gpu.mod_filter, MW_PTX_FILTER, 0, NULL, NULL) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuModuleGetFunction(&g_gpu.fn_filter, g_gpu.mod_filter, "mw_gpu_filter_prefix_u32x4") != CUDA_SUCCESS) return 0;

    /* Allocate 256-u32 (1 KiB) constant config buffers */
    if (g_gpu.cuMemAlloc(&g_gpu.d_cfg0, MW_GPU_WG_SIZE * sizeof(uint32_t)) != CUDA_SUCCESS) return 0;
    if (g_gpu.cuMemAlloc(&g_gpu.d_cfg1, MW_GPU_WG_SIZE * sizeof(uint32_t)) != CUDA_SUCCESS) return 0;

    g_gpu.available = 1;
    return 1;
}

static int ensure_scratch_locked(size_t hay_bytes_padded, size_t blocks) {
    if (hay_bytes_padded > g_gpu.d_hay_cap) {
        if (g_gpu.d_hay) {
            g_gpu.cuMemFree(g_gpu.d_hay);
            g_gpu.d_hay = 0;
            g_gpu.d_hay_cap = 0;
        }
        if (g_gpu.cuMemAlloc(&g_gpu.d_hay, hay_bytes_padded) != CUDA_SUCCESS) {
            return 0;
        }
        g_gpu.d_hay_cap = hay_bytes_padded;
    }
    size_t out_bytes = blocks * sizeof(uint32_t);
    if (out_bytes > g_gpu.d_out_cap) {
        if (g_gpu.d_out) {
            g_gpu.cuMemFree(g_gpu.d_out);
            g_gpu.d_out = 0;
            g_gpu.d_out_cap = 0;
        }
        if (g_gpu.cuMemAlloc(&g_gpu.d_out, out_bytes) != CUDA_SUCCESS) {
            return 0;
        }
        g_gpu.d_out_cap = out_bytes;
    }
    if (blocks > g_gpu.h_out_cap) {
        uint32_t *p = (uint32_t *)realloc(g_gpu.h_out, out_bytes);
        if (!p) return 0;
        g_gpu.h_out = p;
        g_gpu.h_out_cap = blocks;
    }
    return 1;
}

static int upload_cfg_u32_locked(CUdeviceptr d_cfg, uint32_t val) {
    uint32_t buf[MW_GPU_WG_SIZE];
    for (uint32_t i = 0; i < MW_GPU_WG_SIZE; ++i) {
        buf[i] = val;
    }
    return g_gpu.cuMemcpyHtoD(d_cfg, buf, sizeof(buf)) == CUDA_SUCCESS;
}

/*
 * The kernels read the haystack with ld.global.v4.u32, which the compiler lists
 * as requires_align16. A misaligned base traps on the device, so refuse to launch
 * and let the caller use the CPU.
 */
static int hay_aligned16(CUdeviceptr d_hay) {
    return (d_hay & 15u) == 0;
}

static int launch_count_resident_locked(CUdeviceptr d_hay, size_t hay_len, const uint8_t *host_tail,
                                        uint8_t needle, uint64_t *out_count) {
    if (!hay_aligned16(d_hay)) return 0;
    size_t full16 = hay_len & ~(size_t)15;
    uint64_t total = 0;
    if (full16 > 0) {
        size_t words = full16 >> 2;
        size_t blocks = (full16 + MW_GPU_BLOCK_BYTES - 1) / MW_GPU_BLOCK_BYTES;
        if (!ensure_scratch_locked(0, blocks)) return 0;
        uint32_t bcast = (uint32_t)needle * 0x01010101u;
        if (!upload_cfg_u32_locked(g_gpu.d_cfg0, bcast)) return 0;

        uint64_t hay_ptr = (uint64_t)d_hay;
        uint64_t hay_words = (uint64_t)words;
        uint64_t cfg_ptr = (uint64_t)g_gpu.d_cfg0;
        uint64_t cfg_len = (uint64_t)MW_GPU_WG_SIZE;
        uint64_t out_ptr = (uint64_t)g_gpu.d_out;
        uint64_t out_len = (uint64_t)blocks;
        void *params[6] = { &hay_ptr, &hay_words, &cfg_ptr, &cfg_len, &out_ptr, &out_len };

        if (g_gpu.cuLaunchKernel(g_gpu.fn_count, (unsigned int)blocks, 1, 1,
                                 MW_GPU_WG_SIZE, 1, 1, 0, NULL, params, NULL) != CUDA_SUCCESS) {
            return 0;
        }
        if (g_gpu.cuMemcpyDtoH(g_gpu.h_out, g_gpu.d_out, blocks * sizeof(uint32_t)) != CUDA_SUCCESS) {
            return 0;
        }
        for (size_t b = 0; b < blocks; ++b) {
            total += g_gpu.h_out[b];
        }
    }
    for (size_t i = full16; i < hay_len; ++i) {
        if (host_tail[i - full16] == needle) {
            total += 1;
        }
    }
    *out_count = total;
    return 1;
}

static int launch_memchr_resident_locked(CUdeviceptr d_hay, size_t hay_len, const uint8_t *host_tail,
                                         uint8_t needle, uint64_t *out_pos) {
    if (!hay_aligned16(d_hay)) return 0;
    size_t full16 = hay_len & ~(size_t)15;
    if (full16 > 0) {
        size_t words = full16 >> 2;
        size_t blocks = (full16 + MW_GPU_BLOCK_BYTES - 1) / MW_GPU_BLOCK_BYTES;
        if (!ensure_scratch_locked(0, blocks)) return 0;
        uint32_t bcast = (uint32_t)needle * 0x01010101u;
        if (!upload_cfg_u32_locked(g_gpu.d_cfg0, bcast)) return 0;

        uint64_t hay_ptr = (uint64_t)d_hay;
        uint64_t hay_words = (uint64_t)words;
        uint64_t cfg_ptr = (uint64_t)g_gpu.d_cfg0;
        uint64_t cfg_len = (uint64_t)MW_GPU_WG_SIZE;
        uint64_t out_ptr = (uint64_t)g_gpu.d_out;
        uint64_t out_len = (uint64_t)blocks;
        void *params[6] = { &hay_ptr, &hay_words, &cfg_ptr, &cfg_len, &out_ptr, &out_len };

        if (g_gpu.cuLaunchKernel(g_gpu.fn_memchr, (unsigned int)blocks, 1, 1,
                                 MW_GPU_WG_SIZE, 1, 1, 0, NULL, params, NULL) != CUDA_SUCCESS) {
            return 0;
        }
        if (g_gpu.cuMemcpyDtoH(g_gpu.h_out, g_gpu.d_out, blocks * sizeof(uint32_t)) != CUDA_SUCCESS) {
            return 0;
        }
        for (size_t b = 0; b < blocks; ++b) {
            if (g_gpu.h_out[b] != MW_GPU_NOT_FOUND) {
                *out_pos = (uint64_t)g_gpu.h_out[b];
                return 1;
            }
        }
    }
    for (size_t i = full16; i < hay_len; ++i) {
        if (host_tail[i - full16] == needle) {
            *out_pos = (uint64_t)i;
            return 1;
        }
    }
    *out_pos = (uint64_t)hay_len;
    return 1;
}

static void build_prefix_target_mask(const uint8_t *needle, size_t nlen, uint32_t *target, uint32_t *mask) {
    uint32_t t = 0, m = 0;
    size_t k = nlen < 4 ? nlen : 4;
    for (size_t i = 0; i < k; ++i) {
        t |= ((uint32_t)needle[i]) << (i * 8u);
        m |= 0xFFu << (i * 8u);
    }
    *target = t;
    *mask = m;
}

static int launch_filter_resident_locked(CUdeviceptr d_hay, size_t padded_words, size_t blocks,
                                         const uint8_t *needle, size_t nlen) {
    if (!hay_aligned16(d_hay)) return 0;
    if (!ensure_scratch_locked(0, blocks)) return 0;
    uint32_t target = 0, mask = 0;
    build_prefix_target_mask(needle, nlen, &target, &mask);
    if (!upload_cfg_u32_locked(g_gpu.d_cfg0, target)) return 0;
    if (!upload_cfg_u32_locked(g_gpu.d_cfg1, mask)) return 0;

    uint64_t hay_ptr = (uint64_t)d_hay;
    uint64_t hay_words = (uint64_t)padded_words;
    uint64_t cfg0_ptr = (uint64_t)g_gpu.d_cfg0;
    uint64_t cfg0_len = (uint64_t)MW_GPU_WG_SIZE;
    uint64_t cfg1_ptr = (uint64_t)g_gpu.d_cfg1;
    uint64_t cfg1_len = (uint64_t)MW_GPU_WG_SIZE;
    uint64_t out_ptr = (uint64_t)g_gpu.d_out;
    uint64_t out_len = (uint64_t)blocks;
    void *params[8] = {
        &hay_ptr, &hay_words, &cfg0_ptr, &cfg0_len,
        &cfg1_ptr, &cfg1_len, &out_ptr, &out_len
    };
    if (g_gpu.cuLaunchKernel(g_gpu.fn_filter, (unsigned int)blocks, 1, 1,
                             MW_GPU_WG_SIZE, 1, 1, 0, NULL, params, NULL) != CUDA_SUCCESS) {
        return 0;
    }
    if (g_gpu.cuMemcpyDtoH(g_gpu.h_out, g_gpu.d_out, blocks * sizeof(uint32_t)) != CUDA_SUCCESS) {
        return 0;
    }
    return 1;
}

static uint64_t verify_find_from_filter_locked(const uint8_t *hay, size_t hay_len,
                                               const uint8_t *needle, size_t nlen,
                                               size_t blocks) {
    size_t limit = hay_len - nlen + 1;
    for (size_t b = 0; b < blocks; ++b) {
        uint32_t first_hit = g_gpu.h_out[b];
        if (first_hit == MW_GPU_NOT_FOUND) continue;
        size_t pos = (size_t)first_hit;
        if (pos >= limit) break;
        size_t blk_end = (b + 1) * MW_GPU_BLOCK_BYTES;
        if (blk_end > limit) blk_end = limit;
        size_t scan_end = blk_end + nlen - 1;
        if (scan_end > hay_len) scan_end = hay_len;
        uint64_t rel = mw_find_literal_u8_cpu(hay + pos, scan_end - pos, needle, nlen);
        if (rel < scan_end - pos && pos + (size_t)rel < limit) {
            return (uint64_t)(pos + (size_t)rel);
        }
    }
    return (uint64_t)hay_len;
}

static uint64_t verify_lines_from_filter_locked(const uint8_t *hay, size_t hay_len,
                                                const uint8_t *needle, size_t nlen,
                                                size_t blocks) {
    uint64_t total = 0;
    int has_span = 0;
    size_t cur_lo = 0, cur_hi = 0;
    size_t limit = hay_len - nlen + 1;

    for (size_t b = 0; b < blocks; ++b) {
        uint32_t first_hit = g_gpu.h_out[b];
        if (first_hit == MW_GPU_NOT_FOUND) continue;
        size_t pos = (size_t)first_hit;
        if (pos >= limit) break;

        /* Expand [pos, blk_end + nlen - 1) to complete line boundaries */
        size_t lo = pos;
        while (lo > 0 && hay[lo - 1] != '\n') {
            --lo;
        }
        size_t hi = (b + 1) * MW_GPU_BLOCK_BYTES;
        if (hi > limit) hi = limit;
        if (hi > 0) {
            hi = hi - 1 + nlen;
        }
        if (hi > hay_len) hi = hay_len;
        while (hi < hay_len && hay[hi] != '\n') {
            ++hi;
        }
        if (hi < hay_len && hay[hi] == '\n') {
            ++hi;
        }

        if (!has_span) {
            cur_lo = lo;
            cur_hi = hi;
            has_span = 1;
        } else if (lo <= cur_hi) {
            if (hi > cur_hi) cur_hi = hi;
        } else {
            total += mw_count_matching_lines_u8_cpu(hay + cur_lo, cur_hi - cur_lo, needle, nlen);
            cur_lo = lo;
            cur_hi = hi;
        }
    }
    if (has_span) {
        total += mw_count_matching_lines_u8_cpu(hay + cur_lo, cur_hi - cur_lo, needle, nlen);
    }
    return total;
}

static int upload_hay_padded_locked(const uint8_t *hay, size_t hay_len,
                                    CUdeviceptr *d_ptr_out, size_t *padded_words_out, size_t *blocks_out) {
    size_t aligned16 = (hay_len + 15u) & ~(size_t)15u;
    size_t padded_bytes = aligned16 + 16u; /* extra 16B zero pad for overlap word read */
    size_t blocks = (aligned16 + MW_GPU_BLOCK_BYTES - 1) / MW_GPU_BLOCK_BYTES;
    if (blocks == 0) blocks = 1;
    if (!ensure_scratch_locked(padded_bytes, blocks)) return 0;
    if (hay_len > 0) {
        if (g_gpu.cuMemcpyHtoD(g_gpu.d_hay, hay, hay_len) != CUDA_SUCCESS) return 0;
    }
    if (padded_bytes > hay_len) {
        if (g_gpu.cuMemsetD8(g_gpu.d_hay + hay_len, 0, padded_bytes - hay_len) != CUDA_SUCCESS) return 0;
    }
    *d_ptr_out = g_gpu.d_hay;
    *padded_words_out = aligned16 >> 2;
    *blocks_out = blocks;
    return 1;
}

int mw_search_gpu_available(void) {
    pthread_mutex_lock(&g_gpu_mu);
    int ok = gpu_init_locked();
    pthread_mutex_unlock(&g_gpu_mu);
    return ok;
}

const char *mw_search_gpu_device_name(void) {
    pthread_mutex_lock(&g_gpu_mu);
    int ok = gpu_init_locked();
    const char *name = ok ? g_gpu.dev_name : "";
    pthread_mutex_unlock(&g_gpu_mu);
    return name;
}

bool mw_gpu_try_count_byte(const uint8_t *hay, size_t hay_len, uint8_t needle, uint64_t *out) {
    if (hay_len == 0) { *out = 0; return 1; }
    if (hay_len > MW_GPU_MAX_BYTES) return 0;
    pthread_mutex_lock(&g_gpu_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_gpu_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    CUdeviceptr d_hay = 0;
    size_t padded_words = 0, blocks = 0;
    int ok = upload_hay_padded_locked(hay, hay_len, &d_hay, &padded_words, &blocks);
    if (ok) {
        size_t full16 = hay_len & ~(size_t)15;
        ok = launch_count_resident_locked(d_hay, hay_len, hay + full16, needle, out);
    }
    pthread_mutex_unlock(&g_gpu_mu);
    return ok;
}

bool mw_gpu_try_memchr(const uint8_t *hay, size_t hay_len, uint8_t needle, uint64_t *out) {
    if (hay_len == 0) { *out = 0; return 1; }
    if (hay_len > MW_GPU_MAX_BYTES) return 0;
    pthread_mutex_lock(&g_gpu_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_gpu_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    CUdeviceptr d_hay = 0;
    size_t padded_words = 0, blocks = 0;
    int ok = upload_hay_padded_locked(hay, hay_len, &d_hay, &padded_words, &blocks);
    if (ok) {
        size_t full16 = hay_len & ~(size_t)15;
        ok = launch_memchr_resident_locked(d_hay, hay_len, hay + full16, needle, out);
    }
    pthread_mutex_unlock(&g_gpu_mu);
    return ok;
}

bool mw_gpu_try_find_literal(const uint8_t *hay, size_t hay_len,
                            const uint8_t *needle, size_t nlen, uint64_t *out) {
    if (nlen == 0) { *out = 0; return 1; }
    if (nlen > hay_len) { *out = (uint64_t)hay_len; return 1; }
    if (nlen == 1) return mw_gpu_try_memchr(hay, hay_len, needle[0], out);
    if (hay_len > MW_GPU_MAX_BYTES) return 0;
    pthread_mutex_lock(&g_gpu_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_gpu_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    CUdeviceptr d_hay = 0;
    size_t padded_words = 0, blocks = 0;
    int ok = upload_hay_padded_locked(hay, hay_len, &d_hay, &padded_words, &blocks);
    if (ok) {
        ok = launch_filter_resident_locked(d_hay, padded_words, blocks, needle, nlen);
        if (ok) {
            *out = verify_find_from_filter_locked(hay, hay_len, needle, nlen, blocks);
        }
    }
    pthread_mutex_unlock(&g_gpu_mu);
    return ok;
}

bool mw_gpu_try_count_matching_lines(const uint8_t *hay, size_t hay_len,
                                    const uint8_t *needle, size_t nlen, uint64_t *out) {
    if (hay_len == 0) { *out = 0; return 1; }
    if (nlen > hay_len) { *out = 0; return 1; }
    if (nlen == 0) {
        uint64_t nl = 0;
        if (!mw_gpu_try_count_byte(hay, hay_len, '\n', &nl)) return 0;
        if (hay[hay_len - 1] != '\n') nl += 1;
        *out = nl;
        return 1;
    }
    if (hay_len > MW_GPU_MAX_BYTES) return 0;
    pthread_mutex_lock(&g_gpu_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_gpu_mu); return 0; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    CUdeviceptr d_hay = 0;
    size_t padded_words = 0, blocks = 0;
    int ok = upload_hay_padded_locked(hay, hay_len, &d_hay, &padded_words, &blocks);
    if (ok) {
        ok = launch_filter_resident_locked(d_hay, padded_words, blocks, needle, nlen);
        if (ok) {
            *out = verify_lines_from_filter_locked(hay, hay_len, needle, nlen, blocks);
        }
    }
    pthread_mutex_unlock(&g_gpu_mu);
    return ok;
}

/* --- Explicit Resident-VRAM Haystack API (for multi-query high-bandwidth GPU scanning) --- */

struct mw_gpu_haystack {
    CUdeviceptr d_hay;
    const uint8_t *host_ptr;
    size_t hay_len;
    size_t padded_words;
    size_t blocks;
};

mw_gpu_haystack_t *mw_gpu_haystack_create(const uint8_t *hay, size_t hay_len) {
    if (hay_len == 0 || hay_len > MW_GPU_MAX_BYTES) return NULL;
    pthread_mutex_lock(&g_gpu_mu);
    if (!gpu_init_locked()) { pthread_mutex_unlock(&g_gpu_mu); return NULL; }
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);

    size_t aligned16 = (hay_len + 15u) & ~(size_t)15u;
    size_t padded_bytes = aligned16 + 16u;
    size_t blocks = (aligned16 + MW_GPU_BLOCK_BYTES - 1) / MW_GPU_BLOCK_BYTES;
    if (blocks == 0) blocks = 1;

    CUdeviceptr d_ptr = 0;
    if (g_gpu.cuMemAlloc(&d_ptr, padded_bytes) != CUDA_SUCCESS) {
        pthread_mutex_unlock(&g_gpu_mu);
        return NULL;
    }
    if (g_gpu.cuMemcpyHtoD(d_ptr, hay, hay_len) != CUDA_SUCCESS ||
        (padded_bytes > hay_len && g_gpu.cuMemsetD8(d_ptr + hay_len, 0, padded_bytes - hay_len) != CUDA_SUCCESS)) {
        g_gpu.cuMemFree(d_ptr);
        pthread_mutex_unlock(&g_gpu_mu);
        return NULL;
    }
    mw_gpu_haystack_t *h = (mw_gpu_haystack_t *)malloc(sizeof(*h));
    if (!h) {
        g_gpu.cuMemFree(d_ptr);
        pthread_mutex_unlock(&g_gpu_mu);
        return NULL;
    }
    h->d_hay = d_ptr;
    h->host_ptr = hay;
    h->hay_len = hay_len;
    h->padded_words = aligned16 >> 2;
    h->blocks = blocks;
    pthread_mutex_unlock(&g_gpu_mu);
    return h;
}

void mw_gpu_haystack_destroy(mw_gpu_haystack_t *h) {
    if (!h) return;
    pthread_mutex_lock(&g_gpu_mu);
    if (g_gpu.available && h->d_hay) {
        g_gpu.cuCtxSetCurrent(g_gpu.ctx);
        g_gpu.cuMemFree(h->d_hay);
    }
    pthread_mutex_unlock(&g_gpu_mu);
    free(h);
}

uint64_t mw_gpu_haystack_count_byte(mw_gpu_haystack_t *h, uint8_t needle) {
    if (!h) return 0;
    uint64_t out = 0;
    pthread_mutex_lock(&g_gpu_mu);
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    size_t full16 = h->hay_len & ~(size_t)15;
    int ok = launch_count_resident_locked(h->d_hay, h->hay_len, h->host_ptr + full16, needle, &out);
    pthread_mutex_unlock(&g_gpu_mu);
    return ok ? out : mw_count_byte_u8_cpu(h->host_ptr, h->hay_len, needle);
}

uint64_t mw_gpu_haystack_memchr(mw_gpu_haystack_t *h, uint8_t needle) {
    if (!h) return 0;
    uint64_t out = 0;
    pthread_mutex_lock(&g_gpu_mu);
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    size_t full16 = h->hay_len & ~(size_t)15;
    int ok = launch_memchr_resident_locked(h->d_hay, h->hay_len, h->host_ptr + full16, needle, &out);
    pthread_mutex_unlock(&g_gpu_mu);
    return ok ? out : mw_memchr_u8_cpu(h->host_ptr, h->hay_len, needle);
}

uint64_t mw_gpu_haystack_find_literal(mw_gpu_haystack_t *h, const uint8_t *needle, size_t nlen) {
    if (!h) return 0;
    if (nlen == 0) return 0;
    if (nlen > h->hay_len) return (uint64_t)h->hay_len;
    if (nlen == 1) return mw_gpu_haystack_memchr(h, needle[0]);
    pthread_mutex_lock(&g_gpu_mu);
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    int ok = launch_filter_resident_locked(h->d_hay, h->padded_words, h->blocks, needle, nlen);
    uint64_t out = ok ? verify_find_from_filter_locked(h->host_ptr, h->hay_len, needle, nlen, h->blocks) : 0;
    pthread_mutex_unlock(&g_gpu_mu);
    return ok ? out : mw_find_literal_u8_cpu(h->host_ptr, h->hay_len, needle, nlen);
}

uint64_t mw_gpu_haystack_count_matching_lines(mw_gpu_haystack_t *h, const uint8_t *needle, size_t nlen) {
    if (!h) return 0;
    if (h->hay_len == 0 || nlen > h->hay_len) return 0;
    if (nlen == 0) {
        uint64_t nl = mw_gpu_haystack_count_byte(h, '\n');
        if (h->host_ptr[h->hay_len - 1] != '\n') nl += 1;
        return nl;
    }
    pthread_mutex_lock(&g_gpu_mu);
    g_gpu.cuCtxSetCurrent(g_gpu.ctx);
    int ok = launch_filter_resident_locked(h->d_hay, h->padded_words, h->blocks, needle, nlen);
    uint64_t out = ok ? verify_lines_from_filter_locked(h->host_ptr, h->hay_len, needle, nlen, h->blocks) : 0;
    pthread_mutex_unlock(&g_gpu_mu);
    return ok ? out : mw_count_matching_lines_u8_cpu(h->host_ptr, h->hay_len, needle, nlen);
}

#else /* Non-Linux platforms: clean compile-time no-op fallback to CPU */

int mw_search_gpu_available(void) { return 0; }
const char *mw_search_gpu_device_name(void) { return ""; }
bool mw_gpu_try_count_byte(const uint8_t *hay, size_t hay_len, uint8_t needle, uint64_t *out) {
    (void)hay; (void)hay_len; (void)needle; (void)out; return 0;
}
bool mw_gpu_try_memchr(const uint8_t *hay, size_t hay_len, uint8_t needle, uint64_t *out) {
    (void)hay; (void)hay_len; (void)needle; (void)out; return 0;
}
bool mw_gpu_try_find_literal(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen, uint64_t *out) {
    (void)hay; (void)hay_len; (void)needle; (void)nlen; (void)out; return 0;
}
bool mw_gpu_try_count_matching_lines(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen, uint64_t *out) {
    (void)hay; (void)hay_len; (void)needle; (void)nlen; (void)out; return 0;
}
mw_gpu_haystack_t *mw_gpu_haystack_create(const uint8_t *hay, size_t hay_len) {
    (void)hay; (void)hay_len; return NULL;
}
void mw_gpu_haystack_destroy(mw_gpu_haystack_t *h) { (void)h; }
uint64_t mw_gpu_haystack_count_byte(mw_gpu_haystack_t *h, uint8_t needle) { (void)h; (void)needle; return 0; }
uint64_t mw_gpu_haystack_memchr(mw_gpu_haystack_t *h, uint8_t needle) { (void)h; (void)needle; return 0; }
uint64_t mw_gpu_haystack_find_literal(mw_gpu_haystack_t *h, const uint8_t *needle, size_t nlen) {
    (void)h; (void)needle; (void)nlen; return 0;
}
uint64_t mw_gpu_haystack_count_matching_lines(mw_gpu_haystack_t *h, const uint8_t *needle, size_t nlen) {
    (void)h; (void)needle; (void)nlen; return 0;
}

#endif

/* Opaque u64 handle wrappers for Blood FFI resident-VRAM multi-query scans. */
uint64_t mw_gpu_haystack_open(const uint8_t *hay, size_t hay_len) {
    return (uint64_t)(uintptr_t)mw_gpu_haystack_create(hay, hay_len);
}
void mw_gpu_haystack_close(uint64_t handle) {
    mw_gpu_haystack_destroy((mw_gpu_haystack_t *)(uintptr_t)handle);
}
uint64_t mw_gpu_haystack_count_byte_h(uint64_t handle, uint8_t needle) {
    return mw_gpu_haystack_count_byte((mw_gpu_haystack_t *)(uintptr_t)handle, needle);
}
uint64_t mw_gpu_haystack_memchr_h(uint64_t handle, uint8_t needle) {
    return mw_gpu_haystack_memchr((mw_gpu_haystack_t *)(uintptr_t)handle, needle);
}
uint64_t mw_gpu_haystack_find_h(uint64_t handle, const uint8_t *ned, size_t nlen) {
    return mw_gpu_haystack_find_literal((mw_gpu_haystack_t *)(uintptr_t)handle, ned, nlen);
}
uint64_t mw_gpu_haystack_count_lines_h(uint64_t handle, const uint8_t *ned, size_t nlen) {
    return mw_gpu_haystack_count_matching_lines((mw_gpu_haystack_t *)(uintptr_t)handle, ned, nlen);
}
