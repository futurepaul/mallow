/*
 * Resident-VRAM ("DO NOT EVICT") GPU literal line-counter for bgrep.
 *
 * Loads the corpus into GPU VRAM ONCE via lazy-loaded CUDA Driver API
 * (`dlopen("libcuda.so.1")`, zero link-time CUDA dependency) and runs the
 * Lean-certified PTX monoid kernel (`bgrep_gpu_count_lines_u32x4` from
 * `bgrep_ptx.mlw`) across an entire stream of queries with zero CPU fallback
 * at any hit density (0% absent to 100% dense).
 *
 * Environment controls:
 *   MALLOW_GPU=0             -> force warm AVX-512 CPU fallback (exact parity check)
 *   CUDA_VISIBLE_DEVICES=""  -> fall back cleanly to warm AVX-512 CPU
 */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <fcntl.h>
#include <unistd.h>
#include <sys/stat.h>
#include <sys/mman.h>
#include <dlfcn.h>
#include <time.h>

#include "bgrep_ptx_embed.h"

#ifndef MADV_POPULATE_READ
#define MADV_POPULATE_READ 22
#endif

extern uint64_t bgrep_mallow_count_lit_lines(
    const uint8_t *hay, size_t hay_len,
    const uint8_t *needle, size_t nlen,
    uint64_t k1, uint64_t k2, uint64_t single_k
);
extern uint32_t bgrep_mallow_active_tier(void);

typedef int CUresult;
typedef int CUdevice;
typedef void *CUcontext;
typedef void *CUmodule;
typedef void *CUfunction;
typedef void *CUstream;
typedef uint64_t CUdeviceptr;

#define CU_MEMHOSTREGISTER_READ_ONLY 0x08u

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1e3 + ts.tv_nsec * 1e-6;
}

/* English/code ASCII byte-frequency ranks (matches bgrep's probe heuristic). */
static uint8_t byte_rank(uint8_t b) {
    if (b == ' ' || b == 'e' || b == 't' || b == 'a' || b == 'o' || b == 'i' || b == 'n' || b == 's' || b == 'r') return 200;
    if (b >= 'a' && b <= 'z') return 100;
    if (b >= '0' && b <= '9') return 70;
    if (b == '=' || b == ':' || b == '/' || b == '.' || b == '-' || b == '_') return 80;
    if (b >= 'A' && b <= 'Z') {
        if (b == 'Q' || b == 'X' || b == 'Z' || b == 'J' || b == 'K') return 5;
        return 25;
    }
    return 15;
}

static void pick_cpu_probe(const uint8_t *needle, size_t nlen, uint64_t *out_k1, uint64_t *out_k2, uint64_t *out_sk) {
    if (nlen <= 1) {
        *out_k1 = 0; *out_k2 = 0;
        *out_sk = (nlen == 1 && byte_rank(needle[0]) <= 32) ? 0u : nlen;
        return;
    }
    uint64_t k1 = 0, k2 = nlen - 1;
    uint8_t r1 = 255, r2 = 255;
    for (size_t i = 0; i < nlen; ++i) {
        uint8_t r = byte_rank(needle[i]);
        if (r < r1) { r2 = r1; k2 = k1; r1 = r; k1 = i; }
        else if (r < r2 && i != k1) { r2 = r; k2 = i; }
    }
    if (k1 == k2) k2 = (k1 == 0) ? 1 : 0;
    *out_k1 = k1;
    *out_k2 = k2;
    *out_sk = (r1 <= 32) ? k1 : nlen;
}

/* Exact associative 4-field line-match monoid (matches bgrep_ptx.mlw). */
static inline uint32_t combine_state(uint32_t a, uint32_t b) {
    uint32_t a_cnt = a >> 3, a_nl = (a >> 2) & 1u, a_pre = (a >> 1) & 1u, a_suf = a & 1u;
    uint32_t b_cnt = b >> 3, b_nl = (b >> 2) & 1u, b_pre = (b >> 1) & 1u, b_suf = b & 1u;
    uint32_t seam = (a_nl & b_nl) & (a_suf | b_pre);
    uint32_t c_cnt = a_cnt + b_cnt + seam;
    uint32_t c_nl = a_nl | b_nl;
    uint32_t c_pre = a_nl ? a_pre : (a_pre | b_pre);
    uint32_t c_suf = b_nl ? b_suf : (a_suf | b_suf);
    return (c_cnt << 3) | (c_nl << 2) | (c_pre << 1) | c_suf;
}

static inline uint64_t finalize_state(uint32_t s) {
    uint32_t cnt = s >> 3, nl = (s >> 2) & 1u, pre = (s >> 1) & 1u, suf = s & 1u;
    return nl ? (uint64_t)cnt + pre + suf : (uint64_t)pre;
}

typedef struct {
    void *dl;
    CUresult (*cuInit)(unsigned);
    CUresult (*cuDeviceGetCount)(int *);
    CUresult (*cuDeviceGet)(CUdevice *, int);
    CUresult (*cuDeviceGetName)(char *, int, CUdevice);
    CUresult (*cuCtxCreate)(CUcontext *, unsigned, CUdevice);
    CUresult (*cuCtxDestroy)(CUcontext);
    CUresult (*cuModuleLoadDataEx)(CUmodule *, const void *, unsigned, unsigned *, void **);
    CUresult (*cuModuleUnload)(CUmodule);
    CUresult (*cuModuleGetFunction)(CUfunction *, CUmodule, const char *);
    CUresult (*cuMemAlloc)(CUdeviceptr *, size_t);
    CUresult (*cuMemFree)(CUdeviceptr);
    CUresult (*cuMemHostAlloc)(void **, size_t, unsigned);
    CUresult (*cuMemFreeHost)(void *);
    CUresult (*cuMemHostRegister)(void *, size_t, unsigned);
    CUresult (*cuMemHostUnregister)(void *);
    CUresult (*cuMemcpyHtoD)(CUdeviceptr, const void *, size_t);
    CUresult (*cuMemcpyDtoH)(void *, CUdeviceptr, size_t);
    CUresult (*cuMemsetD8)(CUdeviceptr, unsigned char, size_t);
    CUresult (*cuLaunchKernel)(CUfunction, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, CUstream, void **, void **);
    CUresult (*cuStreamSynchronize)(CUstream);

    int active;
    char dev_name[128];
    CUcontext ctx;
    CUmodule mod;
    CUfunction fn;
    CUdeviceptr d_hay;
    CUdeviceptr d_cfg;
    CUdeviceptr d_out;
    uint32_t *h_cfg;
    uint32_t *h_out;
    size_t hay_len;
    size_t padded_words;
    size_t blocks;
    double init_jit_ms;
    double upload_ms;
} GpuResidentCtx;

static int gpu_allowed_by_env(void) {
    const char *mg = getenv("MALLOW_GPU");
    if (mg && strcmp(mg, "0") == 0) return 0;
    const char *cvd = getenv("CUDA_VISIBLE_DEVICES");
    if (cvd && (cvd[0] == '\0' || strcmp(cvd, "-1") == 0 || strcmp(cvd, "none") == 0)) return 0;
    return 1;
}

static int gpu_ctx_init_and_upload(GpuResidentCtx *g, const uint8_t *hay, size_t sz) {
    memset(g, 0, sizeof(*g));
    g->hay_len = sz;
    if (!gpu_allowed_by_env()) return 0;
    if (sz == 0 || sz > (size_t)0xF0000000u) return 0;

    double t0 = now_ms();
    g->dl = dlopen("libcuda.so.1", RTLD_LAZY);
    if (!g->dl) return 0;

    g->cuInit = dlsym(g->dl, "cuInit");
    g->cuDeviceGetCount = dlsym(g->dl, "cuDeviceGetCount");
    g->cuDeviceGet = dlsym(g->dl, "cuDeviceGet");
    g->cuDeviceGetName = dlsym(g->dl, "cuDeviceGetName");
    g->cuCtxCreate = dlsym(g->dl, "cuCtxCreate_v2");
    g->cuCtxDestroy = dlsym(g->dl, "cuCtxDestroy_v2");
    g->cuModuleLoadDataEx = dlsym(g->dl, "cuModuleLoadDataEx");
    g->cuModuleUnload = dlsym(g->dl, "cuModuleUnload");
    g->cuModuleGetFunction = dlsym(g->dl, "cuModuleGetFunction");
    g->cuMemAlloc = dlsym(g->dl, "cuMemAlloc_v2");
    g->cuMemFree = dlsym(g->dl, "cuMemFree_v2");
    g->cuMemHostAlloc = dlsym(g->dl, "cuMemHostAlloc");
    g->cuMemFreeHost = dlsym(g->dl, "cuMemFreeHost");
    g->cuMemHostRegister = dlsym(g->dl, "cuMemHostRegister_v2");
    g->cuMemHostUnregister = dlsym(g->dl, "cuMemHostUnregister");
    g->cuMemcpyHtoD = dlsym(g->dl, "cuMemcpyHtoD_v2");
    g->cuMemcpyDtoH = dlsym(g->dl, "cuMemcpyDtoH_v2");
    g->cuMemsetD8 = dlsym(g->dl, "cuMemsetD8_v2");
    g->cuLaunchKernel = dlsym(g->dl, "cuLaunchKernel");
    g->cuStreamSynchronize = dlsym(g->dl, "cuStreamSynchronize");

    if (!g->cuInit || !g->cuDeviceGetCount || !g->cuDeviceGet || !g->cuCtxCreate ||
        !g->cuModuleLoadDataEx || !g->cuModuleGetFunction || !g->cuMemAlloc ||
        !g->cuMemcpyHtoD || !g->cuMemcpyDtoH || !g->cuMemsetD8 || !g->cuLaunchKernel) {
        return 0;
    }

    if (g->cuInit(0) != 0) return 0;
    int ndev = 0;
    if (g->cuDeviceGetCount(&ndev) != 0 || ndev <= 0) return 0;
    CUdevice dev = 0;
    if (g->cuDeviceGet(&dev, 0) != 0) return 0;
    if (g->cuDeviceGetName) g->cuDeviceGetName(g->dev_name, (int)sizeof(g->dev_name), dev);
    if (g->cuCtxCreate(&g->ctx, 0, dev) != 0) return 0;
    if (g->cuModuleLoadDataEx(&g->mod, BGREP_PTX_DATA, 0, NULL, NULL) != 0) return 0;
    if (g->cuModuleGetFunction(&g->fn, g->mod, "bgrep_gpu_count_lines_u32x4") != 0) return 0;
    g->init_jit_ms = now_ms() - t0;

    size_t aligned16 = (sz + 15u) & ~(size_t)15u;
    size_t padded_bytes = aligned16 + 80u;
    g->padded_words = padded_bytes >> 2;
    g->blocks = (aligned16 + 4095u) / 4096u;
    if (g->blocks == 0) g->blocks = 1;

    /* One-time VRAM allocation + pinned host upload ("DO NOT EVICT"). */
    double tu0 = now_ms();
    if (g->cuMemAlloc(&g->d_hay, padded_bytes) != 0) return 0;
    if ((g->d_hay & 15u) != 0u) return 0; /* Lean launch precondition: requires_align16 */
    if (g->cuMemAlloc(&g->d_cfg, 32u * sizeof(uint32_t)) != 0) return 0;
    if (g->cuMemAlloc(&g->d_out, g->blocks * sizeof(uint32_t)) != 0) return 0;

    if (g->cuMemHostAlloc) {
        if (g->cuMemHostAlloc((void **)&g->h_cfg, 32u * sizeof(uint32_t), 0) != 0) g->h_cfg = NULL;
        if (g->cuMemHostAlloc((void **)&g->h_out, g->blocks * sizeof(uint32_t), 0) != 0) g->h_out = NULL;
    }
    if (!g->h_cfg) g->h_cfg = (uint32_t *)malloc(32u * sizeof(uint32_t));
    if (!g->h_out) g->h_out = (uint32_t *)malloc(g->blocks * sizeof(uint32_t));

    int registered = 0;
    if (g->cuMemHostRegister && (((uintptr_t)hay & 4095u) == 0)) {
        size_t reg_sz = (sz + 4095u) & ~(size_t)4095u;
        if (g->cuMemHostRegister((void *)hay, reg_sz, CU_MEMHOSTREGISTER_READ_ONLY) == 0) {
            registered = 1;
        }
    }
    if (g->cuMemcpyHtoD(g->d_hay, hay, sz) != 0) {
        if (registered && g->cuMemHostUnregister) g->cuMemHostUnregister((void *)hay);
        return 0;
    }
    if (padded_bytes > sz) {
        g->cuMemsetD8(g->d_hay + sz, 0, padded_bytes - sz);
    }
    if (g->cuStreamSynchronize) g->cuStreamSynchronize(NULL);
    g->upload_ms = now_ms() - tu0;
    if (registered && g->cuMemHostUnregister) g->cuMemHostUnregister((void *)hay);

    g->active = 1;
    return 1;
}

static void gpu_ctx_destroy(GpuResidentCtx *g) {
    if (g->d_hay && g->cuMemFree) g->cuMemFree(g->d_hay);
    if (g->d_cfg && g->cuMemFree) g->cuMemFree(g->d_cfg);
    if (g->d_out && g->cuMemFree) g->cuMemFree(g->d_out);
    if (g->h_cfg) { if (g->cuMemFreeHost) g->cuMemFreeHost(g->h_cfg); else free(g->h_cfg); }
    if (g->h_out) { if (g->cuMemFreeHost) g->cuMemFreeHost(g->h_out); else free(g->h_out); }
    if (g->mod && g->cuModuleUnload) g->cuModuleUnload(g->mod);
    if (g->ctx && g->cuCtxDestroy) g->cuCtxDestroy(g->ctx);
    if (g->dl) dlclose(g->dl);
    memset(g, 0, sizeof(*g));
}

static uint64_t gpu_query_resident(GpuResidentCtx *g, const uint8_t *hay, const uint8_t *needle, size_t nlen) {
    if (nlen == 0 || g->hay_len < nlen) return 0u;
    if (!g->active || nlen > 64u) {
        uint64_t k1, k2, sk;
        pick_cpu_probe(needle, nlen, &k1, &k2, &sk);
        return bgrep_mallow_count_lit_lines(hay, g->hay_len, needle, nlen, k1, k2, sk);
    }
    uint32_t *cfg = g->h_cfg;
    memset(cfg, 0, 24u * sizeof(uint32_t));
    cfg[0] = (uint32_t)needle[0] * 0x01010101u;
    uint32_t pfx_t = 0, pfx_m = 0;
    size_t pfx_n = nlen < 4u ? nlen : 4u;
    for (size_t i = 0; i < pfx_n; ++i) {
        pfx_t |= ((uint32_t)needle[i]) << (i * 8u);
        pfx_m |= 0xFFu << (i * 8u);
    }
    cfg[1] = pfx_t;
    cfg[2] = pfx_m;
    cfg[3] = (uint32_t)nlen;
    cfg[4] = (uint32_t)(g->hay_len - nlen + 1u);
    cfg[5] = (uint32_t)g->hay_len;
    for (size_t i = 0; i < nlen; ++i) {
        cfg[8 + (i >> 2)] |= ((uint32_t)needle[i]) << ((i & 3u) * 8u);
    }

    uint64_t hay_ptr = (uint64_t)g->d_hay, hay_len_w = (uint64_t)g->padded_words;
    uint64_t cfg_ptr = (uint64_t)g->d_cfg, cfg_len_w = 32u;
    uint64_t out_ptr = (uint64_t)g->d_out, out_len_w = (uint64_t)g->blocks;
    void *params[6] = { &hay_ptr, &hay_len_w, &cfg_ptr, &cfg_len_w, &out_ptr, &out_len_w };

    g->cuMemcpyHtoD(g->d_cfg, cfg, 24u * sizeof(uint32_t));
    g->cuLaunchKernel(g->fn, (unsigned)g->blocks, 1, 1, 256, 1, 1, 0, NULL, params, NULL);
    g->cuMemcpyDtoH(g->h_out, g->d_out, g->blocks * sizeof(uint32_t));

    uint32_t acc = 0;
    size_t nblk = g->blocks;
    const uint32_t *ho = g->h_out;
    for (size_t b = 0; b < nblk; ++b) {
        acc = combine_state(acc, ho[b]);
    }
    return finalize_state(acc);
}

static uint64_t cpu_query_warm(const uint8_t *hay, size_t hay_len, const uint8_t *needle, size_t nlen) {
    uint64_t k1, k2, sk;
    pick_cpu_probe(needle, nlen, &k1, &k2, &sk);
    return bgrep_mallow_count_lit_lines(hay, hay_len, needle, nlen, k1, k2, sk);
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da < db) ? -1 : (da > db ? 1 : 0);
}

static double median_of(double *arr, int n) {
    qsort(arr, (size_t)n, sizeof(double), cmp_double);
    if (n & 1) return arr[n / 2];
    return 0.5 * (arr[n / 2 - 1] + arr[n / 2]);
}

typedef struct {
    char *text;
    size_t len;
} QueryItem;

static QueryItem *load_queries(const char *path, size_t *out_n) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    size_t cap = 256, n = 0;
    QueryItem *items = (QueryItem *)malloc(cap * sizeof(QueryItem));
    char line[4096];
    while (fgets(line, sizeof(line), f)) {
        size_t l = strlen(line);
        while (l > 0 && (line[l - 1] == '\n' || line[l - 1] == '\r')) l--;
        if (l == 0) continue;
        if (n == cap) {
            cap *= 2;
            items = (QueryItem *)realloc(items, cap * sizeof(QueryItem));
        }
        items[n].text = (char *)malloc(l + 1);
        memcpy(items[n].text, line, l);
        items[n].text[l] = '\0';
        items[n].len = l;
        n++;
    }
    fclose(f);
    *out_n = n;
    return items;
}

static const char *density_bucket(uint64_t hits, uint64_t total_lines) {
    if (hits == 0) return "absent";
    double frac = total_lines ? ((double)hits / (double)total_lines) : 0.0;
    if (frac < 0.005) return "rare";
    if (frac < 0.15) return "medium";
    if (frac < 0.90) return "common";
    return "dense";
}

/*
 * Entry point called from apps/bgrep/main.blood when `--gpu-resident` is passed.
 * Returns process exit code (0 on success, 2 on error).
 */
int32_t bgrep_mallow_gpu_resident_cli(
    const uint8_t *corpus_path_s, size_t corpus_path_len,
    const uint8_t *queries_path_s, size_t queries_path_len,
    uint32_t bench_mode
) {
    char corpus_path[4096], queries_path[4096];
    if (corpus_path_len == 0 || corpus_path_len >= sizeof(corpus_path) ||
        queries_path_len == 0 || queries_path_len >= sizeof(queries_path)) {
        fprintf(stderr, "bgrep --gpu-resident: invalid path\n");
        return 2;
    }
    memcpy(corpus_path, corpus_path_s, corpus_path_len);
    corpus_path[corpus_path_len] = '\0';
    memcpy(queries_path, queries_path_s, queries_path_len);
    queries_path[queries_path_len] = '\0';

    size_t nq = 0;
    QueryItem *qs = load_queries(queries_path, &nq);
    if (!qs || nq == 0) {
        fprintf(stderr, "bgrep --gpu-resident: failed to read queries from '%s'\n", queries_path);
        return 2;
    }

    int fd = open(corpus_path, O_RDONLY);
    if (fd < 0) {
        fprintf(stderr, "bgrep --gpu-resident: failed to open corpus '%s'\n", corpus_path);
        return 2;
    }
    struct stat st;
    if (fstat(fd, &st) != 0) { close(fd); return 2; }
    size_t sz = (size_t)st.st_size;
    uint8_t *hay = (uint8_t *)mmap(NULL, sz > 0 ? sz : 1, PROT_READ, MAP_PRIVATE, fd, 0);
    if (hay == MAP_FAILED) { close(fd); return 2; }
#if defined(__linux__)
    if (sz >= (1u << 20)) (void)madvise(hay, sz, MADV_POPULATE_READ);
#endif

    GpuResidentCtx gpu;
    int gpu_ok = gpu_ctx_init_and_upload(&gpu, hay, sz);

    if (!bench_mode) {
        /* Standard batch query mode: emit `<query>\t<count>\n` for byte-for-byte parity checks. */
        for (size_t i = 0; i < nq; ++i) {
            uint64_t c = gpu_ok
                ? gpu_query_resident(&gpu, hay, (const uint8_t *)qs[i].text, qs[i].len)
                : cpu_query_warm(hay, sz, (const uint8_t *)qs[i].text, qs[i].len);
            printf("%s\t%llu\n", qs[i].text, (unsigned long long)c);
        }
        fflush(stdout);
        gpu_ctx_destroy(&gpu);
        munmap(hay, sz > 0 ? sz : 1);
        close(fd);
        for (size_t i = 0; i < nq; ++i) free(qs[i].text);
        free(qs);
        return 0;
    }

    /* Warm in-process benchmark mode: resident VRAM GPU vs warm AVX-512 CPU in the SAME process! */
    const char *tier_names[] = {"blood-fallback", "base", "avx2", "avx512"};
    uint32_t cpu_tier = bgrep_mallow_active_tier();
    const char *cpu_name = (cpu_tier <= 3u) ? tier_names[cpu_tier] : "unknown";

    /* Count total lines once for density bucketing. */
    uint64_t total_lines = 0;
    for (size_t p = 0; p < sz; ++p) if (hay[p] == '\n') total_lines++;
    if (sz > 0 && hay[sz - 1] != '\n') total_lines++;

    /* Warmup both paths (also touches every host page into L3/DRAM cleanly). */
    for (size_t w = 0; w < (nq < 5 ? nq : 5); ++w) {
        (void)cpu_query_warm(hay, sz, (const uint8_t *)qs[w].text, qs[w].len);
        if (gpu_ok) (void)gpu_query_resident(&gpu, hay, (const uint8_t *)qs[w].text, qs[w].len);
    }

    /* Full-stream parity + paired timing across all N queries (3 interleaved passes -> median per query). */
    const int PASSES = 7;
    double *gpu_med = (double *)calloc(nq, sizeof(double));
    double *cpu_med = (double *)calloc(nq, sizeof(double));
    uint64_t *counts = (uint64_t *)calloc(nq, sizeof(uint64_t));
    size_t mismatches = 0;

    double *g_samples = (double *)malloc((size_t)PASSES * sizeof(double));
    double *c_samples = (double *)malloc((size_t)PASSES * sizeof(double));

    for (size_t i = 0; i < nq; ++i) {
        const uint8_t *nd = (const uint8_t *)qs[i].text;
        size_t nl = qs[i].len;
        uint64_t ref_c = 0;
        for (int p = 0; p < PASSES; ++p) {
            uint64_t gc = 0, cc = 0;
            if ((p + (int)i) & 1) {
                double t0 = now_ms();
                cc = cpu_query_warm(hay, sz, nd, nl);
                c_samples[p] = now_ms() - t0;

                t0 = now_ms();
                gc = gpu_ok ? gpu_query_resident(&gpu, hay, nd, nl) : cpu_query_warm(hay, sz, nd, nl);
                g_samples[p] = now_ms() - t0;
            } else {
                double t0 = now_ms();
                gc = gpu_ok ? gpu_query_resident(&gpu, hay, nd, nl) : cpu_query_warm(hay, sz, nd, nl);
                g_samples[p] = now_ms() - t0;

                t0 = now_ms();
                cc = cpu_query_warm(hay, sz, nd, nl);
                c_samples[p] = now_ms() - t0;
            }
            if (p == 0) ref_c = cc;
            if (gc != cc || cc != ref_c) mismatches++;
        }
        counts[i] = ref_c;
        gpu_med[i] = median_of(g_samples, PASSES);
        cpu_med[i] = median_of(c_samples, PASSES);
    }

    /* Also time one uninterrupted end-to-end stream of all N queries (GPU vs CPU) for cumulative wall time. */
    double t_stream_cpu0 = now_ms();
    uint64_t sum_cpu = 0;
    for (size_t i = 0; i < nq; ++i) {
        sum_cpu += cpu_query_warm(hay, sz, (const uint8_t *)qs[i].text, qs[i].len);
    }
    double stream_cpu_ms = now_ms() - t_stream_cpu0;

    double t_stream_gpu0 = now_ms();
    uint64_t sum_gpu = 0;
    for (size_t i = 0; i < nq; ++i) {
        sum_gpu += gpu_ok
            ? gpu_query_resident(&gpu, hay, (const uint8_t *)qs[i].text, qs[i].len)
            : cpu_query_warm(hay, sz, (const uint8_t *)qs[i].text, qs[i].len);
    }
    double stream_gpu_ms = now_ms() - t_stream_gpu0;
    if (sum_gpu != sum_cpu) mismatches++;

    printf("=== bgrep --gpu-resident --bench ===\n");
    printf("corpus:          %s (%.2f MiB, %zu bytes, %llu lines)\n",
           corpus_path, sz / (1024.0 * 1024.0), sz, (unsigned long long)total_lines);
    printf("queries:         %zu\n", nq);
    printf("cpu_backend:     mallow_%s (warm in-process)\n", cpu_name);
    printf("gpu_backend:     %s (%s)\n",
           gpu_ok ? "cuda_ptx_resident (DO NOT EVICT)" : "cpu_fallback",
           gpu_ok ? gpu.dev_name : "MALLOW_GPU=0 or unavailable");
    if (gpu_ok) {
        printf("gpu_init_jit:    %.2f ms (one-time CUDA ctx + PTX JIT)\n", gpu.init_jit_ms);
        printf("gpu_upload:      %.2f ms (one-time HtoD %.2f MiB -> %.1f GB/s)\n",
               gpu.upload_ms, sz / (1024.0 * 1024.0), (sz / 1e9) / (gpu.upload_ms / 1e3));
    }

    /* Bucket summaries */
    const char *buckets[5] = {"absent", "rare", "medium", "common", "dense"};
    printf("\n%-10s %5s %10s %10s %10s %10s %10s\n",
           "Bucket", "N_q", "CPU ms", "CPU GB/s", "GPU ms", "GPU GB/s", "Speedup");
    printf("-------------------------------------------------------------------------\n");
    for (int bi = 0; bi < 5; ++bi) {
        double *bc = (double *)malloc(nq * sizeof(double));
        double *bg = (double *)malloc(nq * sizeof(double));
        int cnt = 0;
        for (size_t i = 0; i < nq; ++i) {
            if (strcmp(density_bucket(counts[i], total_lines), buckets[bi]) == 0) {
                bc[cnt] = cpu_med[i];
                bg[cnt] = gpu_med[i];
                cnt++;
            }
        }
        if (cnt > 0) {
            double mc = median_of(bc, cnt);
            double mg = median_of(bg, cnt);
            printf("%-10s %5d %10.3f %10.1f %10.3f %10.1f %9.2fx\n",
                   buckets[bi], cnt, mc, (sz / 1e9) / (mc / 1e3),
                   mg, (sz / 1e9) / (mg / 1e3), mc / mg);
        }
        free(bc); free(bg);
    }

    /* Exact cumulative crossover query count */
    double cum_cpu = 0.0, cum_gpu_up = gpu.upload_ms, cum_gpu_cold = gpu.init_jit_ms + gpu.upload_ms;
    size_t cross_up = 0, cross_cold = 0;
    for (size_t i = 0; i < nq; ++i) {
        cum_cpu += cpu_med[i];
        cum_gpu_up += gpu_med[i];
        cum_gpu_cold += gpu_med[i];
        if (cross_up == 0 && cum_gpu_up < cum_cpu) cross_up = i + 1;
        if (cross_cold == 0 && cum_gpu_cold < cum_cpu) cross_cold = i + 1;
    }

    double avg_cpu = stream_cpu_ms / (double)nq;
    double avg_gpu = stream_gpu_ms / (double)nq;
    printf("\n=== Stream Summary (%zu queries in SAME warm process) ===\n", nq);
    printf("warm_cpu_stream:         %.2f ms total (%.3f ms/query, %.1f GB/s eff)\n",
           stream_cpu_ms, avg_cpu, (sz * (double)nq / 1e9) / (stream_cpu_ms / 1e3));
    printf("resident_gpu_stream:     %.2f ms total (%.3f ms/query, %.1f GB/s eff)\n",
           stream_gpu_ms, avg_gpu, (sz * (double)nq / 1e9) / (stream_gpu_ms / 1e3));
    printf("resident_speedup:        %.2fx (steady-state VRAM-resident vs warm AVX-512)\n",
           stream_cpu_ms / stream_gpu_ms);
    if (gpu_ok) {
        printf("amortized_w_upload:      %.2f ms total -> %.2fx (crossover N*_upload = %zu queries)\n",
               gpu.upload_ms + stream_gpu_ms,
               stream_cpu_ms / (gpu.upload_ms + stream_gpu_ms), cross_up);
        printf("amortized_w_init_upload: %.2f ms total -> %.2fx (crossover N*_cold = %zu queries)\n",
               gpu.init_jit_ms + gpu.upload_ms + stream_gpu_ms,
               stream_cpu_ms / (gpu.init_jit_ms + gpu.upload_ms + stream_gpu_ms), cross_cold);
    }
    printf("parity:                  %zu mismatches across %zu queries (%s)\n",
           mismatches, nq, mismatches == 0 ? "0 BYTES DIFFERENT - PASS" : "FAIL");

    free(g_samples); free(c_samples); free(gpu_med); free(cpu_med); free(counts);
    gpu_ctx_destroy(&gpu);
    munmap(hay, sz > 0 ? sz : 1);
    close(fd);
    for (size_t i = 0; i < nq; ++i) free(qs[i].text);
    free(qs);
    return mismatches == 0 ? 0 : 1;
}
