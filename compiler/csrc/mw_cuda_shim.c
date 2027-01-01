/*
 * Mallow v2 zero-SDK NVIDIA CUDA Driver API shim (dlopen("libcuda.so.1"))
 * with pre-cuInit fork-isolated GPU sandbox zygote for trap-safe fault testing.
 */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

typedef int CUresult;
typedef int CUdevice;
typedef void *CUcontext;
typedef void *CUmodule;
typedef void *CUfunction;
typedef void *CUstream;
typedef void *CUevent;
typedef uint64_t CUdeviceptr;

#define CUDA_SUCCESS 0
#define CU_DEV_ATTR_SM_COUNT 16
#define CU_DEV_ATTR_MEM_CLOCK_KHZ 36
#define CU_DEV_ATTR_MEM_BUS_WIDTH 37
#define CU_DEV_ATTR_L2_CACHE_BYTES 38
#define CU_DEV_ATTR_CC_MAJOR 75
#define CU_DEV_ATTR_CC_MINOR 76
#define CU_STREAM_NON_BLOCKING 1
#define CU_JIT_INFO_LOG_BUFFER 3
#define CU_JIT_INFO_LOG_BUFFER_SIZE_BYTES 4
#define CU_JIT_ERROR_LOG_BUFFER 5
#define CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES 6

typedef CUresult (*fn_cuInit)(unsigned int);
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
typedef CUresult (*fn_cuMemAlloc_v2)(CUdeviceptr *, size_t);
typedef CUresult (*fn_cuMemFree_v2)(CUdeviceptr);
typedef CUresult (*fn_cuMemcpyHtoD_v2)(CUdeviceptr, const void *, size_t);
typedef CUresult (*fn_cuMemcpyDtoH_v2)(void *, CUdeviceptr, size_t);
typedef CUresult (*fn_cuStreamCreate)(CUstream *, unsigned int);
typedef CUresult (*fn_cuStreamDestroy_v2)(CUstream);
typedef CUresult (*fn_cuStreamSynchronize)(CUstream);
typedef CUresult (*fn_cuEventCreate)(CUevent *, unsigned int);
typedef CUresult (*fn_cuEventDestroy_v2)(CUevent);
typedef CUresult (*fn_cuEventRecord)(CUevent, CUstream);
typedef CUresult (*fn_cuEventSynchronize)(CUevent);
typedef CUresult (*fn_cuEventElapsedTime)(float *, CUevent, CUevent);
typedef CUresult (*fn_cuLaunchKernel)(CUfunction,
    unsigned int, unsigned int, unsigned int,
    unsigned int, unsigned int, unsigned int,
    unsigned int, CUstream, void **, void **);
typedef CUresult (*fn_cuGetErrorString)(CUresult, const char **);

typedef struct {
    void *handle;
    fn_cuInit cuInit;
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
    fn_cuMemAlloc_v2 cuMemAlloc;
    fn_cuMemFree_v2 cuMemFree;
    fn_cuMemcpyHtoD_v2 cuMemcpyHtoD;
    fn_cuMemcpyDtoH_v2 cuMemcpyDtoH;
    fn_cuStreamCreate cuStreamCreate;
    fn_cuStreamDestroy_v2 cuStreamDestroy;
    fn_cuStreamSynchronize cuStreamSynchronize;
    fn_cuEventCreate cuEventCreate;
    fn_cuEventDestroy_v2 cuEventDestroy;
    fn_cuEventRecord cuEventRecord;
    fn_cuEventSynchronize cuEventSynchronize;
    fn_cuEventElapsedTime cuEventElapsedTime;
    fn_cuLaunchKernel cuLaunchKernel;
    fn_cuGetErrorString cuGetErrorString;
} CudaApi;

typedef struct {
    int32_t cc_major;
    int32_t cc_minor;
    int32_t sm_count;
    int32_t mem_clock_khz;
    int32_t mem_bus_width_bits;
    int32_t l2_cache_bytes;
    double peak_bw_gb_s;
} MwCudaDeviceInfo;

static CudaApi g_api;
static int g_inited = 0;
static CUcontext g_ctx = NULL;
static CUstream g_stream = NULL;
static CUevent g_ev_start = NULL;
static CUevent g_ev_end = NULL;
static MwCudaDeviceInfo g_info;
static char g_dev_name[256] = "unknown";
static char g_last_err[4096] = "";

/* Pre-cuInit fork zygote pipes so isolated GPU tests ALWAYS get a clean CUDA context */
static int g_zygote_req_w = -1;
static int g_zygote_rep_r = -1;
static pid_t g_zygote_pid = -1;

static void set_err(const char *msg) {
    if (!msg) msg = "";
    snprintf(g_last_err, sizeof(g_last_err), "%s", msg);
}

static const char *cuda_err_str(CudaApi *api, CUresult rc) {
    const char *s = NULL;
    if (api && api->cuGetErrorString && api->cuGetErrorString(rc, &s) == CUDA_SUCCESS && s) {
        return s;
    }
    return "CUDA driver error";
}

static int load_cuda_api(CudaApi *api, char *err_out, size_t err_sz) {
    memset(api, 0, sizeof(*api));
    const char *cands[3] = { "libcuda.so.1", "/usr/lib/libcuda.so.1", "/usr/lib64/libcuda.so.1" };
    void *h = NULL;
    for (int i = 0; i < 3; i++) {
        h = dlopen(cands[i], RTLD_LAZY | RTLD_LOCAL);
        if (h) break;
    }
    if (!h) {
        snprintf(err_out, err_sz, "dlopen(libcuda.so.1) failed");
        return -1;
    }
    api->handle = h;
#define LOAD_SYM(field, sym) do { \
    api->field = dlsym(h, sym); \
    if (!api->field) { \
        snprintf(err_out, err_sz, "missing CUDA symbol %s", sym); \
        return -1; \
    } \
} while (0)
    LOAD_SYM(cuInit, "cuInit");
    LOAD_SYM(cuDeviceGetCount, "cuDeviceGetCount");
    LOAD_SYM(cuDeviceGet, "cuDeviceGet");
    LOAD_SYM(cuDeviceGetName, "cuDeviceGetName");
    LOAD_SYM(cuDeviceGetAttribute, "cuDeviceGetAttribute");
    LOAD_SYM(cuCtxCreate, "cuCtxCreate_v2");
    LOAD_SYM(cuCtxDestroy, "cuCtxDestroy_v2");
    LOAD_SYM(cuCtxSynchronize, "cuCtxSynchronize");
    LOAD_SYM(cuModuleLoadDataEx, "cuModuleLoadDataEx");
    LOAD_SYM(cuModuleUnload, "cuModuleUnload");
    LOAD_SYM(cuModuleGetFunction, "cuModuleGetFunction");
    LOAD_SYM(cuMemAlloc, "cuMemAlloc_v2");
    LOAD_SYM(cuMemFree, "cuMemFree_v2");
    LOAD_SYM(cuMemcpyHtoD, "cuMemcpyHtoD_v2");
    LOAD_SYM(cuMemcpyDtoH, "cuMemcpyDtoH_v2");
    LOAD_SYM(cuStreamCreate, "cuStreamCreate");
    LOAD_SYM(cuStreamDestroy, "cuStreamDestroy_v2");
    LOAD_SYM(cuStreamSynchronize, "cuStreamSynchronize");
    LOAD_SYM(cuEventCreate, "cuEventCreate");
    LOAD_SYM(cuEventDestroy, "cuEventDestroy_v2");
    LOAD_SYM(cuEventRecord, "cuEventRecord");
    LOAD_SYM(cuEventSynchronize, "cuEventSynchronize");
    LOAD_SYM(cuEventElapsedTime, "cuEventElapsedTime");
    LOAD_SYM(cuLaunchKernel, "cuLaunchKernel");
    LOAD_SYM(cuGetErrorString, "cuGetErrorString");
#undef LOAD_SYM
    return 0;
}

static int write_full(int fd, const void *buf, size_t n) {
    const uint8_t *p = (const uint8_t *)buf;
    while (n > 0) {
        ssize_t w = write(fd, p, n);
        if (w < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        p += (size_t)w;
        n -= (size_t)w;
    }
    return 0;
}

static int read_full(int fd, void *buf, size_t n) {
    uint8_t *p = (uint8_t *)buf;
    while (n > 0) {
        ssize_t r = read(fd, p, n);
        if (r < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        if (r == 0) return -1;
        p += (size_t)r;
        n -= (size_t)r;
    }
    return 0;
}

typedef struct {
    uint32_t ptx_len;
    uint32_t fn_len;
    uint32_t grid_x;
    uint32_t block_x;
    uint64_t elem_count;
    uint64_t ptr0_misalign;
    int32_t timeout_ms;
} SandboxReq;

typedef struct {
    int32_t status;      /* 0 = ok, 1 = cuda trap/err, -1 = infra error, -2 = timeout */
    int32_t cuda_rc;
    char msg[256];
} SandboxRep;

static int run_sandbox_grandchild(const SandboxReq *req, const char *ptx, const char *fn_name, SandboxRep *rep) {
    memset(rep, 0, sizeof(*rep));
    int secs = (req->timeout_ms + 999) / 1000;
    if (secs < 2) secs = 2;
    alarm((unsigned int)secs);

    CudaApi api;
    if (load_cuda_api(&api, rep->msg, sizeof(rep->msg)) != 0) {
        rep->status = -1;
        rep->cuda_rc = -1;
        return 1;
    }
    CUresult rc = api.cuInit(0);
    if (rc != CUDA_SUCCESS) {
        rep->status = 1;
        rep->cuda_rc = rc;
        snprintf(rep->msg, sizeof(rep->msg), "cuInit failed: %s (%d)", cuda_err_str(&api, rc), rc);
        return 1;
    }
    CUdevice dev = 0;
    rc = api.cuDeviceGet(&dev, 0);
    if (rc != CUDA_SUCCESS) {
        rep->status = 1;
        rep->cuda_rc = rc;
        snprintf(rep->msg, sizeof(rep->msg), "cuDeviceGet failed (%d)", rc);
        return 1;
    }
    CUcontext ctx = NULL;
    rc = api.cuCtxCreate(&ctx, 0, dev);
    if (rc != CUDA_SUCCESS) {
        rep->status = 1;
        rep->cuda_rc = rc;
        snprintf(rep->msg, sizeof(rep->msg), "cuCtxCreate failed (%d)", rc);
        return 1;
    }

    char err_log[2048] = {0};
    unsigned int opts[2] = { CU_JIT_ERROR_LOG_BUFFER, CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES };
    void *vals[2] = { err_log, (void *)(size_t)sizeof(err_log) };
    CUmodule mod = NULL;
    rc = api.cuModuleLoadDataEx(&mod, ptx, 2, opts, vals);
    if (rc != CUDA_SUCCESS) {
        rep->status = 1;
        rep->cuda_rc = rc;
        snprintf(rep->msg, sizeof(rep->msg), "cuModuleLoadDataEx failed (%d): %.180s", rc, err_log);
        api.cuCtxDestroy(ctx);
        return 1;
    }
    CUfunction fn = NULL;
    rc = api.cuModuleGetFunction(&fn, mod, fn_name);
    if (rc != CUDA_SUCCESS) {
        rep->status = 1;
        rep->cuda_rc = rc;
        snprintf(rep->msg, sizeof(rep->msg), "cuModuleGetFunction(%s) failed (%d)", fn_name, rc);
        api.cuModuleUnload(mod);
        api.cuCtxDestroy(ctx);
        return 1;
    }

    size_t n_bytes = (size_t)req->elem_count * sizeof(float);
    if (n_bytes < 64) n_bytes = 64;
    CUdeviceptr d0 = 0, d1 = 0, d2 = 0;
    if ((rc = api.cuMemAlloc(&d0, n_bytes + 64)) != CUDA_SUCCESS ||
        (rc = api.cuMemAlloc(&d1, n_bytes + 64)) != CUDA_SUCCESS ||
        (rc = api.cuMemAlloc(&d2, n_bytes + 64)) != CUDA_SUCCESS) {
        rep->status = 1;
        rep->cuda_rc = rc;
        snprintf(rep->msg, sizeof(rep->msg), "cuMemAlloc failed (%d)", rc);
        if (d0) api.cuMemFree(d0);
        if (d1) api.cuMemFree(d1);
        if (d2) api.cuMemFree(d2);
        api.cuModuleUnload(mod);
        api.cuCtxDestroy(ctx);
        return 1;
    }

    uint64_t p0 = d0 + req->ptr0_misalign;
    uint64_t l0 = req->elem_count;
    uint64_t p1 = d1;
    uint64_t l1 = req->elem_count;
    uint64_t p2 = d2;
    uint64_t l2 = req->elem_count;
    void *params[6] = { &p0, &l0, &p1, &l1, &p2, &l2 };

    rc = api.cuLaunchKernel(fn, req->grid_x, 1, 1, req->block_x, 1, 1, 0, NULL, params, NULL);
    if (rc == CUDA_SUCCESS) {
        rc = api.cuCtxSynchronize();
    }
    if (rc != CUDA_SUCCESS) {
        rep->status = 1;
        rep->cuda_rc = rc;
        snprintf(rep->msg, sizeof(rep->msg), "%s (code %d)", cuda_err_str(&api, rc), rc);
    } else {
        rep->status = 0;
        rep->cuda_rc = 0;
        snprintf(rep->msg, sizeof(rep->msg), "ok");
    }

    api.cuMemFree(d0);
    api.cuMemFree(d1);
    api.cuMemFree(d2);
    api.cuModuleUnload(mod);
    api.cuCtxDestroy(ctx);
    return 0;
}

static void zygote_loop(int req_r, int rep_w) {
#ifdef __linux__
    prctl(PR_SET_PDEATHSIG, SIGKILL);
#endif
    for (;;) {
        SandboxReq req;
        if (read_full(req_r, &req, sizeof(req)) != 0) _exit(0);
        if (req.ptx_len > 4 * 1024 * 1024 || req.fn_len > 1024) _exit(0);
        char *ptx = (char *)malloc(req.ptx_len + 1);
        char *fn = (char *)malloc(req.fn_len + 1);
        if (!ptx || !fn) _exit(1);
        if (read_full(req_r, ptx, req.ptx_len) != 0 || read_full(req_r, fn, req.fn_len) != 0) {
            free(ptx); free(fn); _exit(0);
        }
        ptx[req.ptx_len] = '\0';
        fn[req.fn_len] = '\0';

        int res_pipe[2];
        SandboxRep rep;
        memset(&rep, 0, sizeof(rep));
        if (pipe(res_pipe) != 0) {
            rep.status = -1;
            rep.cuda_rc = -1;
            snprintf(rep.msg, sizeof(rep.msg), "pipe failed");
            write_full(rep_w, &rep, sizeof(rep));
            free(ptx); free(fn);
            continue;
        }

        pid_t child = fork();
        if (child == 0) {
#ifdef __linux__
            prctl(PR_SET_PDEATHSIG, SIGKILL);
#endif
            close(req_r);
            close(rep_w);
            close(res_pipe[0]);
            SandboxRep crep;
            run_sandbox_grandchild(&req, ptx, fn, &crep);
            write_full(res_pipe[1], &crep, sizeof(crep));
            close(res_pipe[1]);
            _exit(0);
        } else if (child < 0) {
            close(res_pipe[0]);
            close(res_pipe[1]);
            rep.status = -1;
            rep.cuda_rc = -1;
            snprintf(rep.msg, sizeof(rep.msg), "fork failed");
        } else {
            close(res_pipe[1]);
            int waited_ms = 0;
            int limit_ms = req.timeout_ms > 0 ? req.timeout_ms : 5000;
            int st = 0;
            int done = 0;
            while (waited_ms < limit_ms) {
                pid_t w = waitpid(child, &st, WNOHANG);
                if (w == child) { done = 1; break; }
                struct timespec ts = { 0, 5 * 1000 * 1000 }; /* 5ms */
                nanosleep(&ts, NULL);
                waited_ms += 5;
            }
            if (!done) {
                kill(child, SIGKILL);
                waitpid(child, &st, 0);
                rep.status = -2;
                rep.cuda_rc = -2;
                snprintf(rep.msg, sizeof(rep.msg), "GPU sandbox timed out after %d ms", limit_ms);
            } else if (read_full(res_pipe[0], &rep, sizeof(rep)) != 0) {
                rep.status = 1;
                rep.cuda_rc = -3;
                snprintf(rep.msg, sizeof(rep.msg), "GPU sandbox child terminated abnormally (status=%d)", st);
            }
            close(res_pipe[0]);
        }

        free(ptx);
        free(fn);
        if (write_full(rep_w, &rep, sizeof(rep)) != 0) _exit(0);
    }
}

static int ensure_zygote(void) {
    if (g_zygote_pid > 0) return 0;
    int req_p[2], rep_p[2];
    if (pipe(req_p) != 0) return -1;
    if (pipe(rep_p) != 0) { close(req_p[0]); close(req_p[1]); return -1; }
    pid_t pid = fork();
    if (pid < 0) {
        close(req_p[0]); close(req_p[1]); close(rep_p[0]); close(rep_p[1]);
        return -1;
    }
    if (pid == 0) {
        close(req_p[1]);
        close(rep_p[0]);
        zygote_loop(req_p[0], rep_p[1]);
        _exit(0);
    }
    close(req_p[0]);
    close(rep_p[1]);
    g_zygote_req_w = req_p[1];
    g_zygote_rep_r = rep_p[0];
    g_zygote_pid = pid;
    return 0;
}

int32_t mw_cuda_open(void) {
    if (g_inited) return 0;
    /* Spawn pre-cuInit sandbox zygote BEFORE parent touches libcuda.so.1! */
    (void)ensure_zygote();

    if (load_cuda_api(&g_api, g_last_err, sizeof(g_last_err)) != 0) {
        return -1;
    }
    CUresult rc = g_api.cuInit(0);
    if (rc != CUDA_SUCCESS) {
        snprintf(g_last_err, sizeof(g_last_err), "cuInit(0) failed: %s (%d)", cuda_err_str(&g_api, rc), rc);
        return rc;
    }
    int count = 0;
    rc = g_api.cuDeviceGetCount(&count);
    if (rc != CUDA_SUCCESS || count <= 0) {
        set_err("no CUDA-capable GPU detected");
        return -2;
    }
    CUdevice dev = 0;
    rc = g_api.cuDeviceGet(&dev, 0);
    if (rc != CUDA_SUCCESS) {
        snprintf(g_last_err, sizeof(g_last_err), "cuDeviceGet failed (%d)", rc);
        return rc;
    }
    memset(g_dev_name, 0, sizeof(g_dev_name));
    g_api.cuDeviceGetName(g_dev_name, (int)sizeof(g_dev_name) - 1, dev);

    memset(&g_info, 0, sizeof(g_info));
    g_api.cuDeviceGetAttribute(&g_info.cc_major, CU_DEV_ATTR_CC_MAJOR, dev);
    g_api.cuDeviceGetAttribute(&g_info.cc_minor, CU_DEV_ATTR_CC_MINOR, dev);
    g_api.cuDeviceGetAttribute(&g_info.sm_count, CU_DEV_ATTR_SM_COUNT, dev);
    g_api.cuDeviceGetAttribute(&g_info.mem_clock_khz, CU_DEV_ATTR_MEM_CLOCK_KHZ, dev);
    g_api.cuDeviceGetAttribute(&g_info.mem_bus_width_bits, CU_DEV_ATTR_MEM_BUS_WIDTH, dev);
    g_api.cuDeviceGetAttribute(&g_info.l2_cache_bytes, CU_DEV_ATTR_L2_CACHE_BYTES, dev);
    if (g_info.mem_clock_khz > 0 && g_info.mem_bus_width_bits > 0) {
        g_info.peak_bw_gb_s = (double)g_info.mem_clock_khz * 2.0 * ((double)g_info.mem_bus_width_bits / 8.0) / 1e6;
    } else {
        g_info.peak_bw_gb_s = 0.0;
    }

    rc = g_api.cuCtxCreate(&g_ctx, 0, dev);
    if (rc != CUDA_SUCCESS) {
        snprintf(g_last_err, sizeof(g_last_err), "cuCtxCreate_v2 failed: %s (%d)", cuda_err_str(&g_api, rc), rc);
        return rc;
    }
    rc = g_api.cuStreamCreate(&g_stream, CU_STREAM_NON_BLOCKING);
    if (rc != CUDA_SUCCESS) {
        snprintf(g_last_err, sizeof(g_last_err), "cuStreamCreate failed (%d)", rc);
        return rc;
    }
    rc = g_api.cuEventCreate(&g_ev_start, 0);
    if (rc == CUDA_SUCCESS) rc = g_api.cuEventCreate(&g_ev_end, 0);
    if (rc != CUDA_SUCCESS) {
        snprintf(g_last_err, sizeof(g_last_err), "cuEventCreate failed (%d)", rc);
        return rc;
    }
    g_inited = 1;
    set_err("");
    return 0;
}

int32_t mw_cuda_device_info(MwCudaDeviceInfo *out) {
    if (!g_inited || !out) return -1;
    *out = g_info;
    return 0;
}

int32_t mw_cuda_device_name(uint8_t *buf, size_t len) {
    if (!g_inited || !buf || len == 0) return 0;
    size_t n = strlen(g_dev_name);
    if (n > len) n = len;
    memcpy(buf, g_dev_name, n);
    return (int32_t)n;
}

int32_t mw_cuda_last_error(uint8_t *buf, size_t len) {
    if (!buf || len == 0) return 0;
    size_t n = strlen(g_last_err);
    if (n > len) n = len;
    memcpy(buf, g_last_err, n);
    return (int32_t)n;
}

uint64_t mw_cuda_module_load_ptx(const uint8_t *ptx, size_t ptx_len) {
    if (!g_inited || !ptx || ptx_len == 0) return 0;
    char *zptx = (char *)malloc(ptx_len + 1);
    if (!zptx) return 0;
    memcpy(zptx, ptx, ptx_len);
    zptx[ptx_len] = '\0';

    char info_log[4096] = {0};
    char err_log[4096] = {0};
    unsigned int opts[4] = {
        CU_JIT_INFO_LOG_BUFFER, CU_JIT_INFO_LOG_BUFFER_SIZE_BYTES,
        CU_JIT_ERROR_LOG_BUFFER, CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES
    };
    void *vals[4] = {
        info_log, (void *)(size_t)sizeof(info_log),
        err_log, (void *)(size_t)sizeof(err_log)
    };
    CUmodule mod = NULL;
    CUresult rc = g_api.cuModuleLoadDataEx(&mod, zptx, 4, opts, vals);
    free(zptx);
    if (rc != CUDA_SUCCESS) {
        snprintf(g_last_err, sizeof(g_last_err), "cuModuleLoadDataEx failed (%d %s): %.3000s",
                 rc, cuda_err_str(&g_api, rc), err_log);
        return 0;
    }
    return (uint64_t)(uintptr_t)mod;
}

int32_t mw_cuda_module_unload(uint64_t mod_h) {
    if (!g_inited || mod_h == 0) return 0;
    return g_api.cuModuleUnload((CUmodule)(uintptr_t)mod_h);
}

uint64_t mw_cuda_module_get_fn(uint64_t mod_h, const uint8_t *name, size_t name_len) {
    if (!g_inited || mod_h == 0 || !name || name_len == 0 || name_len > 512) return 0;
    char zname[520];
    memcpy(zname, name, name_len);
    zname[name_len] = '\0';
    CUfunction fn = NULL;
    CUresult rc = g_api.cuModuleGetFunction(&fn, (CUmodule)(uintptr_t)mod_h, zname);
    if (rc != CUDA_SUCCESS) {
        snprintf(g_last_err, sizeof(g_last_err), "cuModuleGetFunction(%s) failed (%d)", zname, rc);
        return 0;
    }
    return (uint64_t)(uintptr_t)fn;
}

uint64_t mw_cuda_alloc(uint64_t byte_size) {
    if (!g_inited || byte_size == 0) return 0;
    CUdeviceptr dptr = 0;
    CUresult rc = g_api.cuMemAlloc(&dptr, (size_t)byte_size);
    if (rc != CUDA_SUCCESS) {
        snprintf(g_last_err, sizeof(g_last_err), "cuMemAlloc(%llu) failed (%d)", (unsigned long long)byte_size, rc);
        return 0;
    }
    return dptr;
}

int32_t mw_cuda_free(uint64_t dptr) {
    if (!g_inited || dptr == 0) return 0;
    return g_api.cuMemFree(dptr);
}

int32_t mw_cuda_htod_f32(uint64_t dptr, const float *src, size_t count) {
    if (!g_inited || dptr == 0 || !src) return -1;
    CUresult rc = g_api.cuMemcpyHtoD(dptr, src, count * sizeof(float));
    if (rc != CUDA_SUCCESS) {
        snprintf(g_last_err, sizeof(g_last_err), "cuMemcpyHtoD failed (%d)", rc);
    }
    return rc;
}

int32_t mw_cuda_dtoh_f32(float *dst, size_t count, uint64_t dptr) {
    if (!g_inited || dptr == 0 || !dst) return -1;
    CUresult rc = g_api.cuMemcpyDtoH(dst, dptr, count * sizeof(float));
    if (rc != CUDA_SUCCESS) {
        snprintf(g_last_err, sizeof(g_last_err), "cuMemcpyDtoH failed (%d)", rc);
    }
    return rc;
}

int32_t mw_cuda_launch_3buf(
    uint64_t fn_h, uint32_t grid_x, uint32_t block_x,
    uint64_t p0, uint64_t l0, uint64_t p1, uint64_t l1, uint64_t p2, uint64_t l2,
    int32_t require_align16, uint32_t iters, double *out_ms
) {
    if (!g_inited || fn_h == 0 || grid_x == 0 || block_x == 0 || iters == 0) return -1;
    if (require_align16 && ((p0 % 16) != 0 || (p1 % 16) != 0 || (p2 % 16) != 0)) {
        set_err("16-byte alignment assertion failed before v4 GPU kernel launch");
        return -16;
    }
    void *params[6] = { &p0, &l0, &p1, &l1, &p2, &l2 };
    CUfunction fn = (CUfunction)(uintptr_t)fn_h;

    CUresult rc = g_api.cuEventRecord(g_ev_start, g_stream);
    if (rc != CUDA_SUCCESS) return rc;
    for (uint32_t i = 0; i < iters; i++) {
        rc = g_api.cuLaunchKernel(fn, grid_x, 1, 1, block_x, 1, 1, 0, g_stream, params, NULL);
        if (rc != CUDA_SUCCESS) {
            snprintf(g_last_err, sizeof(g_last_err), "cuLaunchKernel failed (%d %s)", rc, cuda_err_str(&g_api, rc));
            return rc;
        }
    }
    rc = g_api.cuEventRecord(g_ev_end, g_stream);
    if (rc != CUDA_SUCCESS) return rc;
    rc = g_api.cuEventSynchronize(g_ev_end);
    if (rc != CUDA_SUCCESS) {
        snprintf(g_last_err, sizeof(g_last_err), "cuEventSynchronize failed (%d %s)", rc, cuda_err_str(&g_api, rc));
        return rc;
    }
    float ms = 0.0f;
    rc = g_api.cuEventElapsedTime(&ms, g_ev_start, g_ev_end);
    if (rc != CUDA_SUCCESS) return rc;
    if (out_ms) *out_ms = (double)ms / (double)iters;
    return 0;
}

int32_t mw_cuda_launch_3buf_f32(
    uint64_t fn_h, uint32_t grid_x, uint32_t block_x,
    uint64_t p0, uint64_t l0, uint64_t p1, uint64_t l1, uint64_t p2, uint64_t l2,
    float scalar_f32, int32_t require_align16, uint32_t iters, double *out_ms
) {
    if (!g_inited || fn_h == 0 || grid_x == 0 || block_x == 0 || iters == 0) return -1;
    if (require_align16 && ((p0 % 16) != 0 || (p1 % 16) != 0 || (p2 % 16) != 0)) {
        set_err("16-byte alignment assertion failed before v4 GPU kernel launch");
        return -16;
    }
    void *params[7] = { &p0, &l0, &p1, &l1, &p2, &l2, &scalar_f32 };
    CUfunction fn = (CUfunction)(uintptr_t)fn_h;

    CUresult rc = g_api.cuEventRecord(g_ev_start, g_stream);
    if (rc != CUDA_SUCCESS) return rc;
    for (uint32_t i = 0; i < iters; i++) {
        rc = g_api.cuLaunchKernel(fn, grid_x, 1, 1, block_x, 1, 1, 0, g_stream, params, NULL);
        if (rc != CUDA_SUCCESS) {
            snprintf(g_last_err, sizeof(g_last_err), "cuLaunchKernel failed (%d %s)", rc, cuda_err_str(&g_api, rc));
            return rc;
        }
    }
    rc = g_api.cuEventRecord(g_ev_end, g_stream);
    if (rc != CUDA_SUCCESS) return rc;
    rc = g_api.cuEventSynchronize(g_ev_end);
    if (rc != CUDA_SUCCESS) {
        snprintf(g_last_err, sizeof(g_last_err), "cuEventSynchronize failed (%d %s)", rc, cuda_err_str(&g_api, rc));
        return rc;
    }
    float ms = 0.0f;
    rc = g_api.cuEventElapsedTime(&ms, g_ev_start, g_ev_end);
    if (rc != CUDA_SUCCESS) return rc;
    if (out_ms) *out_ms = (double)ms / (double)iters;
    return 0;
}

int32_t mw_cuda_launch_3buf_u32_f32(
    uint64_t fn_h, uint32_t grid_x, uint32_t block_x,
    uint64_t p0, uint64_t l0, uint64_t p1, uint64_t l1, uint64_t p2, uint64_t l2,
    uint32_t scalar_u32, float scalar_f32, int32_t require_align16, uint32_t iters, double *out_ms
) {
    if (!g_inited || fn_h == 0 || grid_x == 0 || block_x == 0 || iters == 0) return -1;
    if (require_align16 && ((p0 % 16) != 0 || (p1 % 16) != 0 || (p2 % 16) != 0)) {
        set_err("16-byte alignment assertion failed before v4 GPU kernel launch");
        return -16;
    }
    void *params[8] = { &p0, &l0, &p1, &l1, &p2, &l2, &scalar_u32, &scalar_f32 };
    CUfunction fn = (CUfunction)(uintptr_t)fn_h;

    CUresult rc = g_api.cuEventRecord(g_ev_start, g_stream);
    if (rc != CUDA_SUCCESS) return rc;
    for (uint32_t i = 0; i < iters; i++) {
        rc = g_api.cuLaunchKernel(fn, grid_x, 1, 1, block_x, 1, 1, 0, g_stream, params, NULL);
        if (rc != CUDA_SUCCESS) {
            snprintf(g_last_err, sizeof(g_last_err), "cuLaunchKernel failed (%d %s)", rc, cuda_err_str(&g_api, rc));
            return rc;
        }
    }
    rc = g_api.cuEventRecord(g_ev_end, g_stream);
    if (rc != CUDA_SUCCESS) return rc;
    rc = g_api.cuEventSynchronize(g_ev_end);
    if (rc != CUDA_SUCCESS) {
        snprintf(g_last_err, sizeof(g_last_err), "cuEventSynchronize failed (%d %s)", rc, cuda_err_str(&g_api, rc));
        return rc;
    }
    float ms = 0.0f;
    rc = g_api.cuEventElapsedTime(&ms, g_ev_start, g_ev_end);
    if (rc != CUDA_SUCCESS) return rc;
    if (out_ms) *out_ms = (double)ms / (double)iters;
    return 0;
}

int32_t mw_cuda_sync(void) {
    if (!g_inited) return -1;
    CUresult rc = g_api.cuStreamSynchronize(g_stream);
    if (rc != CUDA_SUCCESS) return rc;
    return g_api.cuCtxSynchronize();
}

int32_t mw_cuda_launch_isolated(
    const uint8_t *ptx, size_t ptx_len,
    const uint8_t *fn_name, size_t fn_name_len,
    uint32_t grid_x, uint32_t block_x,
    uint64_t elem_count,
    uint64_t ptr0_misalign,
    int32_t timeout_ms,
    int32_t *out_cuda_rc
) {
    if (!ptx || ptx_len == 0 || !fn_name || fn_name_len == 0) return -1;
    if (ensure_zygote() != 0) {
        set_err("failed to start pre-cuInit fork sandbox zygote");
        return -1;
    }
    SandboxReq req;
    req.ptx_len = (uint32_t)ptx_len;
    req.fn_len = (uint32_t)fn_name_len;
    req.grid_x = grid_x;
    req.block_x = block_x;
    req.elem_count = elem_count;
    req.ptr0_misalign = ptr0_misalign;
    req.timeout_ms = timeout_ms;

    if (write_full(g_zygote_req_w, &req, sizeof(req)) != 0 ||
        write_full(g_zygote_req_w, ptx, ptx_len) != 0 ||
        write_full(g_zygote_req_w, fn_name, fn_name_len) != 0) {
        set_err("sandbox zygote pipe write failed");
        return -1;
    }
    SandboxRep rep;
    if (read_full(g_zygote_rep_r, &rep, sizeof(rep)) != 0) {
        set_err("sandbox zygote pipe read failed");
        return -1;
    }
    set_err(rep.msg);
    if (out_cuda_rc) *out_cuda_rc = rep.cuda_rc;
    return rep.status;
}
