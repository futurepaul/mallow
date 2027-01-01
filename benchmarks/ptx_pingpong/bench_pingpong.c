/*
 * Zero-SDK CUDA Driver Benchmark for Mallow PTX 1-Barrier Ping-Pong Parity Proof.
 *
 * Loads libcuda.so.1 dynamically via dlopen (no -lcuda link dependency),
 * JIT-compiles two Lean-certified PTX modules (tile_2barrier.ptx and
 * tile_1barrier_pingpong.ptx), inspects NVIDIA driver PTXAS JIT stats
 * (registers, static shared memory, local/spill bytes, occupancy), verifies
 * 0-byte bit-exact parity against a C11 IEEE-754 scalar reference, and runs
 * paired randomized interleaved CUDA-event benchmarks with 95% paired
 * bootstrap confidence intervals.
 *
 * Usage:
 *   bench_pingpong <ptx_2barrier> <ptx_1barrier_pingpong> [options]
 *     --wg <int>         workgroup size (default: 64)
 *     --rounds <int>     advection-relaxation rounds per block (default: 256)
 *     --blocks <int>     grid block count (default: 262144)
 *     --cpu-blocks <int> blocks checked against CPU scalar ref (0 = all, default: 16384)
 *     --pairs <int>      paired interleaved runs (default: 31, min: 21)
 *     --warmup <int>     warmup pairs (default: 6)
 *     --seed <u64>       PRNG seed for pair ordering & bootstrap (default: 0x50707120270101ULL)
 *     --fn2 <name>       entry name for 2-barrier PTX (default: upwind_tile_2barrier)
 *     --fn1 <name>       entry name for 1-barrier PTX (default: upwind_tile_1barrier_pingpong)
 */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef int CUresult;
typedef int CUdevice;
typedef void *CUcontext;
typedef void *CUmodule;
typedef void *CUfunction;
typedef void *CUstream;
typedef void *CUevent;
typedef uint64_t CUdeviceptr;

#define CUDA_SUCCESS 0
#define CU_EVENT_DEFAULT 0

/* CUjit_option */
#define CU_JIT_INFO_LOG_BUFFER 3u
#define CU_JIT_INFO_LOG_BUFFER_SIZE_BYTES 4u
#define CU_JIT_ERROR_LOG_BUFFER 5u
#define CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES 6u
#define CU_JIT_LOG_VERBOSE 12u

/* CUfunction_attribute */
#define CU_FUNC_ATTRIBUTE_MAX_THREADS_PER_BLOCK 0
#define CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES 1
#define CU_FUNC_ATTRIBUTE_CONST_SIZE_BYTES 2
#define CU_FUNC_ATTRIBUTE_LOCAL_SIZE_BYTES 3
#define CU_FUNC_ATTRIBUTE_NUM_REGS 4
#define CU_FUNC_ATTRIBUTE_PTX_VERSION 5
#define CU_FUNC_ATTRIBUTE_BINARY_VERSION 6

/* CUdevice_attribute */
#define CU_DEVICE_ATTRIBUTE_MAX_THREADS_PER_BLOCK 1
#define CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK 8
#define CU_DEVICE_ATTRIBUTE_WARP_SIZE 10
#define CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT 16
#define CU_DEVICE_ATTRIBUTE_MAX_THREADS_PER_MULTIPROCESSOR 39
#define CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR 75
#define CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR 76
#define CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_MULTIPROCESSOR 81
#define CU_DEVICE_ATTRIBUTE_MAX_BLOCKS_PER_MULTIPROCESSOR 106

typedef CUresult (*fn_cuInit)(unsigned int);
typedef CUresult (*fn_cuGetErrorString)(CUresult, const char **);
typedef CUresult (*fn_cuDeviceGetCount)(int *);
typedef CUresult (*fn_cuDeviceGet)(CUdevice *, int);
typedef CUresult (*fn_cuDeviceGetName)(char *, int, CUdevice);
typedef CUresult (*fn_cuDeviceGetAttribute)(int *, int, CUdevice);
typedef CUresult (*fn_cuCtxCreate_v2)(CUcontext *, unsigned int, CUdevice);
typedef CUresult (*fn_cuCtxDestroy_v2)(CUcontext);
typedef CUresult (*fn_cuCtxSynchronize)(void);
typedef CUresult (*fn_cuModuleLoadDataEx)(CUmodule *, const void *, unsigned int, unsigned int *, void **);
typedef CUresult (*fn_cuModuleUnload)(CUmodule);
typedef CUresult (*fn_cuModuleGetFunction)(CUfunction *, CUmodule, const char *);
typedef CUresult (*fn_cuFuncGetAttribute)(int *, int, CUfunction);
typedef CUresult (*fn_cuOccupancyMaxActiveBlocksPerMultiprocessor)(int *, CUfunction, int, size_t);
typedef CUresult (*fn_cuMemAlloc_v2)(CUdeviceptr *, size_t);
typedef CUresult (*fn_cuMemFree_v2)(CUdeviceptr);
typedef CUresult (*fn_cuMemcpyHtoD_v2)(CUdeviceptr, const void *, size_t);
typedef CUresult (*fn_cuMemcpyDtoH_v2)(void *, CUdeviceptr, size_t);
typedef CUresult (*fn_cuMemsetD8_v2)(CUdeviceptr, unsigned char, size_t);
typedef CUresult (*fn_cuEventCreate)(CUevent *, unsigned int);
typedef CUresult (*fn_cuEventDestroy_v2)(CUevent);
typedef CUresult (*fn_cuEventRecord)(CUevent, CUstream);
typedef CUresult (*fn_cuEventSynchronize)(CUevent);
typedef CUresult (*fn_cuEventElapsedTime)(float *, CUevent, CUevent);
typedef CUresult (*fn_cuLaunchKernel)(
    CUfunction,
    unsigned int, unsigned int, unsigned int,
    unsigned int, unsigned int, unsigned int,
    unsigned int, CUstream, void **, void **);

typedef struct {
    void *dl;
    fn_cuInit cuInit;
    fn_cuGetErrorString cuGetErrorString;
    fn_cuDeviceGetCount cuDeviceGetCount;
    fn_cuDeviceGet cuDeviceGet;
    fn_cuDeviceGetName cuDeviceGetName;
    fn_cuDeviceGetAttribute cuDeviceGetAttribute;
    fn_cuCtxCreate_v2 cuCtxCreate;
    fn_cuCtxDestroy_v2 cuCtxDestroy;
    fn_cuCtxSynchronize cuCtxSynchronize;
    fn_cuModuleLoadDataEx cuModuleLoadDataEx;
    fn_cuModuleUnload cuModuleUnload;
    fn_cuModuleGetFunction cuModuleGetFunction;
    fn_cuFuncGetAttribute cuFuncGetAttribute;
    fn_cuOccupancyMaxActiveBlocksPerMultiprocessor cuOccMaxBlocks;
    fn_cuMemAlloc_v2 cuMemAlloc;
    fn_cuMemFree_v2 cuMemFree;
    fn_cuMemcpyHtoD_v2 cuMemcpyHtoD;
    fn_cuMemcpyDtoH_v2 cuMemcpyDtoH;
    fn_cuMemsetD8_v2 cuMemsetD8;
    fn_cuEventCreate cuEventCreate;
    fn_cuEventDestroy_v2 cuEventDestroy;
    fn_cuEventRecord cuEventRecord;
    fn_cuEventSynchronize cuEventSynchronize;
    fn_cuEventElapsedTime cuEventElapsedTime;
    fn_cuLaunchKernel cuLaunchKernel;
} CudaApi;

static CudaApi cu;

static void cu_check(CUresult r, const char *what) {
    if (r == CUDA_SUCCESS) return;
    const char *msg = "unknown CUDA error";
    if (cu.cuGetErrorString) {
        const char *s = NULL;
        if (cu.cuGetErrorString(r, &s) == CUDA_SUCCESS && s) msg = s;
    }
    fprintf(stderr, "FATAL: %s failed (CUresult=%d: %s)\n", what, r, msg);
    exit(1);
}

static void load_cuda(void) {
    const char *cands[3] = { "libcuda.so.1", "/usr/lib/libcuda.so.1", "/usr/lib64/libcuda.so.1" };
    void *h = NULL;
    for (int i = 0; i < 3; ++i) {
        h = dlopen(cands[i], RTLD_LAZY | RTLD_LOCAL);
        if (h) break;
    }
    if (!h) {
        fprintf(stderr, "FATAL: could not dlopen libcuda.so.1 (%s)\n", dlerror());
        exit(1);
    }
    cu.dl = h;

#define LOAD(field, sym) do { \
    void *_p = dlsym(h, sym); \
    if (!_p) { fprintf(stderr, "FATAL: missing symbol %s in libcuda.so.1\n", sym); exit(1); } \
    memcpy(&cu.field, &_p, sizeof(cu.field)); \
} while (0)
    LOAD(cuInit, "cuInit");
    LOAD(cuGetErrorString, "cuGetErrorString");
    LOAD(cuDeviceGetCount, "cuDeviceGetCount");
    LOAD(cuDeviceGet, "cuDeviceGet");
    LOAD(cuDeviceGetName, "cuDeviceGetName");
    LOAD(cuDeviceGetAttribute, "cuDeviceGetAttribute");
    LOAD(cuCtxCreate, "cuCtxCreate_v2");
    LOAD(cuCtxDestroy, "cuCtxDestroy_v2");
    LOAD(cuCtxSynchronize, "cuCtxSynchronize");
    LOAD(cuModuleLoadDataEx, "cuModuleLoadDataEx");
    LOAD(cuModuleUnload, "cuModuleUnload");
    LOAD(cuModuleGetFunction, "cuModuleGetFunction");
    LOAD(cuFuncGetAttribute, "cuFuncGetAttribute");
    LOAD(cuOccMaxBlocks, "cuOccupancyMaxActiveBlocksPerMultiprocessor");
    LOAD(cuMemAlloc, "cuMemAlloc_v2");
    LOAD(cuMemFree, "cuMemFree_v2");
    LOAD(cuMemcpyHtoD, "cuMemcpyHtoD_v2");
    LOAD(cuMemcpyDtoH, "cuMemcpyDtoH_v2");
    LOAD(cuMemsetD8, "cuMemsetD8_v2");
    LOAD(cuEventCreate, "cuEventCreate");
    LOAD(cuEventDestroy, "cuEventDestroy_v2");
    LOAD(cuEventRecord, "cuEventRecord");
    LOAD(cuEventSynchronize, "cuEventSynchronize");
    LOAD(cuEventElapsedTime, "cuEventElapsedTime");
    LOAD(cuLaunchKernel, "cuLaunchKernel");
#undef LOAD
}

static char *read_text_file(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) {
        fprintf(stderr, "FATAL: cannot open %s\n", path);
        exit(1);
    }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    if (sz < 0) {
        fprintf(stderr, "FATAL: ftell failed for %s\n", path);
        exit(1);
    }
    rewind(f);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) {
        fprintf(stderr, "FATAL: out of memory reading %s\n", path);
        exit(1);
    }
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) {
        fprintf(stderr, "FATAL: short read for %s\n", path);
        exit(1);
    }
    buf[sz] = '\0';
    fclose(f);
    return buf;
}

typedef struct {
    CUmodule mod;
    CUfunction fn;
    int regs;
    int smem_bytes;
    int local_bytes;
    int const_bytes;
    int max_threads_per_block;
    int ptx_ver;
    int bin_ver;
    int active_blocks_per_sm;
    char info_log[8192];
} KernelInfo;

static KernelInfo load_ptx_kernel(const char *ptx_path, const char *fn_name, int wg_size) {
    KernelInfo ki;
    memset(&ki, 0, sizeof(ki));
    char *ptx_src = read_text_file(ptx_path);

    char err_log[8192];
    memset(err_log, 0, sizeof(err_log));
    unsigned int info_sz = (unsigned int)sizeof(ki.info_log);
    unsigned int err_sz = (unsigned int)sizeof(err_log);

    unsigned int opts[5] = {
        CU_JIT_INFO_LOG_BUFFER_SIZE_BYTES,
        CU_JIT_INFO_LOG_BUFFER,
        CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES,
        CU_JIT_ERROR_LOG_BUFFER,
        CU_JIT_LOG_VERBOSE
    };
    void *vals[5] = {
        (void *)(uintptr_t)info_sz,
        ki.info_log,
        (void *)(uintptr_t)err_sz,
        err_log,
        (void *)(uintptr_t)1u
    };

    CUresult r = cu.cuModuleLoadDataEx(&ki.mod, ptx_src, 5, opts, vals);
    free(ptx_src);
    if (r != CUDA_SUCCESS) {
        fprintf(stderr, "FATAL: cuModuleLoadDataEx(%s) failed: %d\nJIT error log:\n%s\n",
                ptx_path, r, err_log);
        exit(1);
    }

    cu_check(cu.cuModuleGetFunction(&ki.fn, ki.mod, fn_name), "cuModuleGetFunction");
    cu_check(cu.cuFuncGetAttribute(&ki.regs, CU_FUNC_ATTRIBUTE_NUM_REGS, ki.fn), "NUM_REGS");
    cu_check(cu.cuFuncGetAttribute(&ki.smem_bytes, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, ki.fn), "SHARED_SIZE");
    cu_check(cu.cuFuncGetAttribute(&ki.local_bytes, CU_FUNC_ATTRIBUTE_LOCAL_SIZE_BYTES, ki.fn), "LOCAL_SIZE");
    cu_check(cu.cuFuncGetAttribute(&ki.const_bytes, CU_FUNC_ATTRIBUTE_CONST_SIZE_BYTES, ki.fn), "CONST_SIZE");
    cu_check(cu.cuFuncGetAttribute(&ki.max_threads_per_block, CU_FUNC_ATTRIBUTE_MAX_THREADS_PER_BLOCK, ki.fn), "MAX_THREADS");
    cu_check(cu.cuFuncGetAttribute(&ki.ptx_ver, CU_FUNC_ATTRIBUTE_PTX_VERSION, ki.fn), "PTX_VER");
    cu_check(cu.cuFuncGetAttribute(&ki.bin_ver, CU_FUNC_ATTRIBUTE_BINARY_VERSION, ki.fn), "BIN_VER");
    cu_check(cu.cuOccMaxBlocks(&ki.active_blocks_per_sm, ki.fn, wg_size, 0), "cuOccupancyMaxActiveBlocksPerMultiprocessor");
    return ki;
}

/* Exact IEEE-754 scalar reference matching both PTX kernels bit-for-bit. */
static void upwind_cpu_ref(const float *rhs, float *out, uint32_t blocks, uint32_t wg, uint32_t rounds) {
    float *buf_a = (float *)malloc((size_t)wg * sizeof(float));
    float *buf_b = (float *)malloc((size_t)wg * sizeof(float));
    float *rhs_s = (float *)malloc((size_t)wg * sizeof(float));
    if (!buf_a || !buf_b || !rhs_s) {
        fprintf(stderr, "FATAL: OOM in CPU ref\n");
        exit(1);
    }
    uint32_t mask = wg - 1u;
    for (uint32_t b = 0; b < blocks; ++b) {
        size_t base = (size_t)b * wg;
        for (uint32_t t = 0; t < wg; ++t) {
            float s = rhs[base + t];
            buf_a[t] = s;
            rhs_s[t] = 0.125f * s;
        }
        for (uint32_t r = 0; r < rounds; ++r) {
            for (uint32_t t = 0; t < wg; ++t) {
                float up = buf_a[(t + mask) & mask];
                float inner = fmaf(0.375f, buf_a[t], rhs_s[t]);
                buf_b[t] = fmaf(0.5f, up, inner);
            }
            float *tmp = buf_a;
            buf_a = buf_b;
            buf_b = tmp;
        }
        memcpy(out + base, buf_a, (size_t)wg * sizeof(float));
    }
    free(buf_a);
    free(buf_b);
    free(rhs_s);
}

static uint64_t fnv1a_64(const void *data, size_t bytes) {
    const uint8_t *p = (const uint8_t *)data;
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < bytes; ++i) {
        h ^= (uint64_t)p[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static size_t count_diff_bytes(const void *a, const void *b, size_t bytes) {
    const uint8_t *pa = (const uint8_t *)a;
    const uint8_t *pb = (const uint8_t *)b;
    size_t diff = 0;
    for (size_t i = 0; i < bytes; ++i) {
        if (pa[i] != pb[i]) diff++;
    }
    return diff;
}

static uint64_t rng_next(uint64_t *state) {
    uint64_t x = *state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    *state = x;
    return x * 2685821657736338717ULL;
}

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a;
    double y = *(const double *)b;
    return (x > y) - (x < y);
}

static double sorted_quantile(const double *sorted, int n, double q) {
    double idx = q * (double)(n - 1);
    int lo = (int)floor(idx);
    int hi = (int)ceil(idx);
    if (lo < 0) lo = 0;
    if (hi >= n) hi = n - 1;
    double frac = idx - (double)lo;
    return sorted[lo] * (1.0 - frac) + sorted[hi] * frac;
}

static double median_copy(const double *arr, int n, double *scratch) {
    memcpy(scratch, arr, (size_t)n * sizeof(double));
    qsort(scratch, (size_t)n, sizeof(double), cmp_double);
    return sorted_quantile(scratch, n, 0.5);
}

static float launch_and_time(CUfunction fn, uint32_t blocks, uint32_t wg,
                             CUdeviceptr d_rhs, CUdeviceptr d_out, uint64_t count,
                             CUevent ev_start, CUevent ev_stop) {
    uint64_t rhs_ptr = (uint64_t)d_rhs;
    uint64_t rhs_len = count;
    uint64_t out_ptr = (uint64_t)d_out;
    uint64_t out_len = count;
    void *params[4] = { &rhs_ptr, &rhs_len, &out_ptr, &out_len };

    cu_check(cu.cuEventRecord(ev_start, NULL), "cuEventRecord(start)");
    cu_check(cu.cuLaunchKernel(fn, blocks, 1, 1, wg, 1, 1, 0, NULL, params, NULL), "cuLaunchKernel");
    cu_check(cu.cuEventRecord(ev_stop, NULL), "cuEventRecord(stop)");
    cu_check(cu.cuEventSynchronize(ev_stop), "cuEventSynchronize");
    float ms = 0.0f;
    cu_check(cu.cuEventElapsedTime(&ms, ev_start, ev_stop), "cuEventElapsedTime");
    return ms;
}

static void print_kernel_info(const char *label, const KernelInfo *ki, int wg_size, int max_threads_sm) {
    int active_threads = ki->active_blocks_per_sm * wg_size;
    double occ_pct = 100.0 * (double)active_threads / (double)max_threads_sm;
    printf("  [%s]\n", label);
    printf("    registers/thread      : %d\n", ki->regs);
    printf("    static shared mem/CTA : %d bytes\n", ki->smem_bytes);
    printf("    local/spill mem/thr   : %d bytes\n", ki->local_bytes);
    printf("    const mem             : %d bytes\n", ki->const_bytes);
    printf("    PTX / SASS version    : sm_%d / sm_%d\n", ki->ptx_ver, ki->bin_ver);
    printf("    occupancy             : %d active CTAs/SM (%d / %d threads = %.1f%%)\n",
           ki->active_blocks_per_sm, active_threads, max_threads_sm, occ_pct);
    if (ki->info_log[0] != '\0') {
        printf("    ptxas JIT log:\n");
        const char *p = ki->info_log;
        while (*p) {
            const char *nl = strchr(p, '\n');
            if (nl) {
                if (nl > p) printf("      %.*s\n", (int)(nl - p), p);
                p = nl + 1;
            } else {
                if (*p) printf("      %s\n", p);
                break;
            }
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <ptx_2barrier> <ptx_1barrier_pingpong> [--wg N] [--rounds R] [--blocks B] [--cpu-blocks C] [--pairs P] [--warmup W] [--seed S] [--fn2 NAME] [--fn1 NAME]\n", argv[0]);
        return 2;
    }
    const char *ptx2_path = argv[1];
    const char *ptx1_path = argv[2];
    uint32_t wg = 64;
    uint32_t rounds = 256;
    uint32_t blocks = 262144;
    uint32_t cpu_blocks_arg = 16384;
    int pairs = 31;
    int warmup = 6;
    uint64_t seed = 0x50707120270101ULL;
    const char *fn2_name = "upwind_tile_2barrier";
    const char *fn1_name = "upwind_tile_1barrier_pingpong";

    for (int i = 3; i < argc; ++i) {
        if (strcmp(argv[i], "--wg") == 0 && i + 1 < argc) wg = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--rounds") == 0 && i + 1 < argc) rounds = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--blocks") == 0 && i + 1 < argc) blocks = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--cpu-blocks") == 0 && i + 1 < argc) cpu_blocks_arg = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--pairs") == 0 && i + 1 < argc) pairs = atoi(argv[++i]);
        else if (strcmp(argv[i], "--warmup") == 0 && i + 1 < argc) warmup = atoi(argv[++i]);
        else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) seed = strtoull(argv[++i], NULL, 0);
        else if (strcmp(argv[i], "--fn2") == 0 && i + 1 < argc) fn2_name = argv[++i];
        else if (strcmp(argv[i], "--fn1") == 0 && i + 1 < argc) fn1_name = argv[++i];
        else {
            fprintf(stderr, "Unknown option: %s\n", argv[i]);
            return 2;
        }
    }
    if (pairs < 21) {
        fprintf(stderr, "FATAL: --pairs must be >= 21 (got %d)\n", pairs);
        return 2;
    }

    load_cuda();
    cu_check(cu.cuInit(0), "cuInit");
    int dev_count = 0;
    cu_check(cu.cuDeviceGetCount(&dev_count), "cuDeviceGetCount");
    if (dev_count <= 0) {
        fprintf(stderr, "FATAL: no CUDA devices found\n");
        return 1;
    }
    CUdevice dev = 0;
    cu_check(cu.cuDeviceGet(&dev, 0), "cuDeviceGet");
    char dev_name[256];
    cu_check(cu.cuDeviceGetName(dev_name, (int)sizeof(dev_name), dev), "cuDeviceGetName");
    int cc_maj = 0, cc_min = 0, sm_count = 0, max_thr_sm = 0, max_smem_sm = 0, max_smem_blk = 0, max_blk_sm = 0;
    cu_check(cu.cuDeviceGetAttribute(&cc_maj, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, dev), "CC_MAJ");
    cu_check(cu.cuDeviceGetAttribute(&cc_min, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR, dev), "CC_MIN");
    cu_check(cu.cuDeviceGetAttribute(&sm_count, CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT, dev), "SM_COUNT");
    cu_check(cu.cuDeviceGetAttribute(&max_thr_sm, CU_DEVICE_ATTRIBUTE_MAX_THREADS_PER_MULTIPROCESSOR, dev), "MAX_THR_SM");
    cu_check(cu.cuDeviceGetAttribute(&max_smem_sm, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_MULTIPROCESSOR, dev), "MAX_SMEM_SM");
    cu_check(cu.cuDeviceGetAttribute(&max_smem_blk, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK, dev), "MAX_SMEM_BLK");
    cu_check(cu.cuDeviceGetAttribute(&max_blk_sm, CU_DEVICE_ATTRIBUTE_MAX_BLOCKS_PER_MULTIPROCESSOR, dev), "MAX_BLK_SM");

    CUcontext ctx = NULL;
    cu_check(cu.cuCtxCreate(&ctx, 0, dev), "cuCtxCreate");

    printf("=== Mallow PTX 1-Barrier Ping-Pong GPU Benchmark ===\n");
    printf("Device  : %s (sm_%d%d, %d SMs, %d max threads/SM, %d B SMEM/SM, %d B SMEM/CTA, %d max CTAs/SM)\n",
           dev_name, cc_maj, cc_min, sm_count, max_thr_sm, max_smem_sm, max_smem_blk, max_blk_sm);
    printf("Workload: 1D Upwind Advection-Relaxation PDE tile solver (CFL=0.5, cross-warp periodic tile)\n");
    printf("Config  : blocks=%u, workgroup=%u, elements=%llu (%.2f MiB), rounds=%u, pairs=%d, warmup=%d, seed=0x%llx\n\n",
           blocks, wg, (unsigned long long)blocks * wg,
           (double)((uint64_t)blocks * wg * sizeof(float)) / (1024.0 * 1024.0),
           rounds, pairs, warmup, (unsigned long long)seed);

    KernelInfo k2 = load_ptx_kernel(ptx2_path, fn2_name, (int)wg);
    KernelInfo k1 = load_ptx_kernel(ptx1_path, fn1_name, (int)wg);

    printf("Kernel Compilation & Occupancy (NVIDIA Driver PTXAS JIT):\n");
    print_kernel_info("tile_2barrier (2 barriers/round, single-half)", &k2, (int)wg, max_thr_sm);
    print_kernel_info("tile_1barrier_pingpong (1 barrier/round, alternating-half)", &k1, (int)wg, max_thr_sm);
    printf("\n");

    uint64_t count = (uint64_t)blocks * wg;
    size_t bytes = (size_t)count * sizeof(float);

    float *h_rhs = (float *)malloc(bytes);
    float *h_out2 = (float *)malloc(bytes);
    float *h_out1 = (float *)malloc(bytes);
    if (!h_rhs || !h_out2 || !h_out1) {
        fprintf(stderr, "FATAL: host allocation failed\n");
        return 1;
    }

    /* Deterministic spatially varying forcing field in [1.0, 2.0) — zero denormals, sensitive to every round. */
    uint64_t init_rng = 0x123456789ABCDEF0ULL;
    for (uint64_t i = 0; i < count; ++i) {
        uint32_t bits = (uint32_t)(rng_next(&init_rng) >> 41);
        uint32_t fbits = 0x3F800000u | bits;
        memcpy(&h_rhs[i], &fbits, sizeof(float));
    }

    CUdeviceptr d_rhs = 0, d_out2 = 0, d_out1 = 0;
    cu_check(cu.cuMemAlloc(&d_rhs, bytes), "cuMemAlloc(d_rhs)");
    cu_check(cu.cuMemAlloc(&d_out2, bytes), "cuMemAlloc(d_out2)");
    cu_check(cu.cuMemAlloc(&d_out1, bytes), "cuMemAlloc(d_out1)");
    cu_check(cu.cuMemcpyHtoD(d_rhs, h_rhs, bytes), "cuMemcpyHtoD(d_rhs)");
    cu_check(cu.cuMemsetD8(d_out2, 0, bytes), "cuMemsetD8(d_out2)");
    cu_check(cu.cuMemsetD8(d_out1, 0, bytes), "cuMemsetD8(d_out1)");

    CUevent ev_start = NULL, ev_stop = NULL;
    cu_check(cu.cuEventCreate(&ev_start, CU_EVENT_DEFAULT), "cuEventCreate(start)");
    cu_check(cu.cuEventCreate(&ev_stop, CU_EVENT_DEFAULT), "cuEventCreate(stop)");

    /* Parity check: full GPU-vs-GPU + CPU scalar reference */
    (void)launch_and_time(k2.fn, blocks, wg, d_rhs, d_out2, count, ev_start, ev_stop);
    (void)launch_and_time(k1.fn, blocks, wg, d_rhs, d_out1, count, ev_start, ev_stop);
    cu_check(cu.cuMemcpyDtoH(h_out2, d_out2, bytes), "cuMemcpyDtoH(out2)");
    cu_check(cu.cuMemcpyDtoH(h_out1, d_out1, bytes), "cuMemcpyDtoH(out1)");

    uint32_t cpu_blocks = (cpu_blocks_arg == 0 || cpu_blocks_arg > blocks) ? blocks : cpu_blocks_arg;
    size_t cpu_bytes = (size_t)cpu_blocks * wg * sizeof(float);
    float *h_ref = (float *)malloc(cpu_bytes);
    if (!h_ref) {
        fprintf(stderr, "FATAL: host ref allocation failed\n");
        return 1;
    }
    upwind_cpu_ref(h_rhs, h_ref, cpu_blocks, wg, rounds);

    size_t diff_gpu_gpu = count_diff_bytes(h_out2, h_out1, bytes);
    size_t diff_2b_cpu = count_diff_bytes(h_out2, h_ref, cpu_bytes);
    size_t diff_1p_cpu = count_diff_bytes(h_out1, h_ref, cpu_bytes);

    uint64_t hash_2b = fnv1a_64(h_out2, bytes);
    uint64_t hash_1p = fnv1a_64(h_out1, bytes);
    uint64_t hash_cpu_sub = fnv1a_64(h_ref, cpu_bytes);
    uint64_t hash_2b_sub = fnv1a_64(h_out2, cpu_bytes);
    uint64_t hash_1p_sub = fnv1a_64(h_out1, cpu_bytes);

    printf("Bit-Exact Parity Receipt:\n");
    printf("  GPU tile_2barrier vs GPU tile_1barrier_pingpong (%zu bytes, %u blocks): %zu BYTES DIFFERENT\n",
           bytes, blocks, diff_gpu_gpu);
    printf("  GPU tile_2barrier vs CPU scalar ref             (%zu bytes, %u blocks): %zu BYTES DIFFERENT\n",
           cpu_bytes, cpu_blocks, diff_2b_cpu);
    printf("  GPU tile_1barrier_pingpong vs CPU scalar ref    (%zu bytes, %u blocks): %zu BYTES DIFFERENT\n",
           cpu_bytes, cpu_blocks, diff_1p_cpu);
    printf("  FNV1a-64 full grid  : 2barrier=0x%016llx  1barrier_pingpong=0x%016llx\n",
           (unsigned long long)hash_2b, (unsigned long long)hash_1p);
    printf("  FNV1a-64 CPU-checked: cpu=0x%016llx  2b=0x%016llx  1p=0x%016llx\n",
           (unsigned long long)hash_cpu_sub, (unsigned long long)hash_2b_sub, (unsigned long long)hash_1p_sub);
    printf("  Sample outputs [0..3]: %.7f, %.7f, %.7f, %.7f\n\n",
           h_out1[0], h_out1[1], h_out1[2], h_out1[3]);

    if (diff_gpu_gpu != 0 || diff_2b_cpu != 0 || diff_1p_cpu != 0) {
        fprintf(stderr, "FATAL: parity verification FAILED!\n");
        return 1;
    }

    /* Interleaved warmup */
    for (int w = 0; w < warmup; ++w) {
        (void)launch_and_time(k2.fn, blocks, wg, d_rhs, d_out2, count, ev_start, ev_stop);
        (void)launch_and_time(k1.fn, blocks, wg, d_rhs, d_out1, count, ev_start, ev_stop);
    }
    cu_check(cu.cuCtxSynchronize(), "cuCtxSynchronize(post-warmup)");

    /* Paired randomized interleaved timing */
    double *t2 = (double *)malloc((size_t)pairs * sizeof(double));
    double *t1 = (double *)malloc((size_t)pairs * sizeof(double));
    double *ratios = (double *)malloc((size_t)pairs * sizeof(double));
    int *order_1_first = (int *)malloc((size_t)pairs * sizeof(int));

    uint64_t prng = seed;
    int first_1p_count = 0;
    for (int i = 0; i < pairs; ++i) {
        int one_first = (int)(rng_next(&prng) & 1u);
        order_1_first[i] = one_first;
        if (one_first) {
            first_1p_count++;
            t1[i] = (double)launch_and_time(k1.fn, blocks, wg, d_rhs, d_out1, count, ev_start, ev_stop);
            t2[i] = (double)launch_and_time(k2.fn, blocks, wg, d_rhs, d_out2, count, ev_start, ev_stop);
        } else {
            t2[i] = (double)launch_and_time(k2.fn, blocks, wg, d_rhs, d_out2, count, ev_start, ev_stop);
            t1[i] = (double)launch_and_time(k1.fn, blocks, wg, d_rhs, d_out1, count, ev_start, ev_stop);
        }
        ratios[i] = t2[i] / t1[i];
    }

    double *s2 = (double *)malloc((size_t)pairs * sizeof(double));
    double *s1 = (double *)malloc((size_t)pairs * sizeof(double));
    double *sr = (double *)malloc((size_t)pairs * sizeof(double));
    memcpy(s2, t2, (size_t)pairs * sizeof(double));
    memcpy(s1, t1, (size_t)pairs * sizeof(double));
    memcpy(sr, ratios, (size_t)pairs * sizeof(double));
    qsort(s2, (size_t)pairs, sizeof(double), cmp_double);
    qsort(s1, (size_t)pairs, sizeof(double), cmp_double);
    qsort(sr, (size_t)pairs, sizeof(double), cmp_double);

    double med2 = sorted_quantile(s2, pairs, 0.5);
    double med1 = sorted_quantile(s1, pairs, 0.5);
    double p25_2 = sorted_quantile(s2, pairs, 0.25);
    double p75_2 = sorted_quantile(s2, pairs, 0.75);
    double p25_1 = sorted_quantile(s1, pairs, 0.25);
    double p75_1 = sorted_quantile(s1, pairs, 0.75);

    double sum2 = 0.0, sum1 = 0.0, log_sum = 0.0;
    int wins = 0;
    for (int i = 0; i < pairs; ++i) {
        sum2 += t2[i];
        sum1 += t1[i];
        log_sum += log(ratios[i]);
        if (t1[i] < t2[i]) wins++;
    }
    double mean2 = sum2 / pairs;
    double mean1 = sum1 / pairs;
    double geom_speedup = exp(log_sum / pairs);
    double med_ratio = sorted_quantile(sr, pairs, 0.5);
    double ratio_of_meds = med2 / med1;

    /* 10,000 paired bootstrap resamples */
    const int BOOT = 10000;
    double *boot_med_ratio = (double *)malloc((size_t)BOOT * sizeof(double));
    double *boot_geom = (double *)malloc((size_t)BOOT * sizeof(double));
    double *b2 = (double *)malloc((size_t)pairs * sizeof(double));
    double *b1 = (double *)malloc((size_t)pairs * sizeof(double));
    double *scratch = (double *)malloc((size_t)pairs * sizeof(double));

    for (int b = 0; b < BOOT; ++b) {
        double blog = 0.0;
        for (int i = 0; i < pairs; ++i) {
            int idx = (int)(rng_next(&prng) % (uint64_t)pairs);
            b2[i] = t2[idx];
            b1[i] = t1[idx];
            blog += log(t2[idx] / t1[idx]);
        }
        double bm2 = median_copy(b2, pairs, scratch);
        double bm1 = median_copy(b1, pairs, scratch);
        boot_med_ratio[b] = bm2 / bm1;
        boot_geom[b] = exp(blog / pairs);
    }
    qsort(boot_med_ratio, (size_t)BOOT, sizeof(double), cmp_double);
    qsort(boot_geom, (size_t)BOOT, sizeof(double), cmp_double);

    double ci_med_lo = sorted_quantile(boot_med_ratio, BOOT, 0.025);
    double ci_med_hi = sorted_quantile(boot_med_ratio, BOOT, 0.975);
    double ci_geo_lo = sorted_quantile(boot_geom, BOOT, 0.025);
    double ci_geo_hi = sorted_quantile(boot_geom, BOOT, 0.975);

    double total_barriers_2b = (double)blocks * (double)rounds * 2.0;
    double total_barriers_1p = (double)blocks * (double)rounds * 1.0;

    printf("Paired Interleaved GPU Timing Results (%d pairs, randomized order: 1p-first=%d / 2b-first=%d):\n",
           pairs, first_1p_count, pairs - first_1p_count);
    printf("  tile_2barrier          : median=%.4f ms  mean=%.4f ms  IQR=[%.4f, %.4f]  min=%.4f  max=%.4f\n",
           med2, mean2, p25_2, p75_2, s2[0], s2[pairs - 1]);
    printf("  tile_1barrier_pingpong : median=%.4f ms  mean=%.4f ms  IQR=[%.4f, %.4f]  min=%.4f  max=%.4f\n",
           med1, mean1, p25_1, p75_1, s1[0], s1[pairs - 1]);
    printf("  CTA barriers/launch    : %.0f (2-barrier) -> %.0f (1-barrier ping-pong, -50.0%%)\n",
           total_barriers_2b, total_barriers_1p);
    printf("  Paired wins (1b < 2b)  : %d / %d\n", wins, pairs);
    printf("  Speedup (ratio of meds): %.4fx  (95%% paired bootstrap CI: [%.4fx, %.4fx])\n",
           ratio_of_meds, ci_med_lo, ci_med_hi);
    printf("  Speedup (geom mean)    : %.4fx  (95%% paired bootstrap CI: [%.4fx, %.4fx])\n",
           geom_speedup, ci_geo_lo, ci_geo_hi);
    printf("  Speedup (med of pairs) : %.4fx  (min=%.4fx, max=%.4fx)\n",
           med_ratio, sr[0], sr[pairs - 1]);

    free(boot_med_ratio); free(boot_geom); free(b2); free(b1); free(scratch);
    free(s2); free(s1); free(sr); free(t2); free(t1); free(ratios); free(order_1_first);
    free(h_rhs); free(h_ref); free(h_out2); free(h_out1);
    cu.cuEventDestroy(ev_start);
    cu.cuEventDestroy(ev_stop);
    cu.cuMemFree(d_rhs);
    cu.cuMemFree(d_out2);
    cu.cuMemFree(d_out1);
    cu.cuModuleUnload(k2.mod);
    cu.cuModuleUnload(k1.mod);
    cu.cuCtxDestroy(ctx);
    return 0;
}
