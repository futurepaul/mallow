// Runs the PTX kernels through the NVIDIA driver. No CUDA SDK is needed.
#include "host.h"
#include <dlfcn.h>

typedef unsigned long long ptr;
#define CU(f, ...) static int (*f)(__VA_ARGS__)
CU(cuInit, unsigned);
CU(cuDeviceGet, int *, int);
CU(cuDeviceGetName, char *, int, int);
CU(cuCtxCreate, void **, unsigned, int);
CU(cuCtxSynchronize, void);
CU(cuModuleLoadData, void **, const void *);
CU(cuModuleGetFunction, void **, void *, const char *);
CU(cuMemAlloc, ptr *, size_t);
CU(cuMemcpyHtoD, ptr, const void *, size_t);
CU(cuMemcpyDtoH, void *, ptr, size_t);
CU(cuLaunchKernel, void *, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, void *, void **, void **);
#define OK(call) MUST((call) == 0)

static void *kernels[OPS];
static ptr framebuffer, images, masks, cmds;

static ptr upload(const void *data, size_t bytes) {
    ptr p;
    OK(cuMemAlloc(&p, bytes ? bytes : 4));
    if (bytes) OK(cuMemcpyHtoD(p, data, bytes));
    return p;
}

static const char *target_open(const Scene *s, size_t fb_words, const char *artifacts) {
    static char name[128];
    void *lib = dlopen("libcuda.so.1", RTLD_NOW | RTLD_LOCAL), *ctx;
    MUST(lib);
#define LOAD(f, symbol) *(void **)&f = dlsym(lib, symbol); MUST(f)
    LOAD(cuInit, "cuInit"); LOAD(cuDeviceGet, "cuDeviceGet"); LOAD(cuDeviceGetName, "cuDeviceGetName");
    LOAD(cuCtxCreate, "cuCtxCreate_v2"); LOAD(cuCtxSynchronize, "cuCtxSynchronize");
    LOAD(cuModuleLoadData, "cuModuleLoadData"); LOAD(cuModuleGetFunction, "cuModuleGetFunction");
    LOAD(cuMemAlloc, "cuMemAlloc_v2"); LOAD(cuMemcpyHtoD, "cuMemcpyHtoD_v2");
    LOAD(cuMemcpyDtoH, "cuMemcpyDtoH_v2"); LOAD(cuLaunchKernel, "cuLaunchKernel");
    int device;
    OK(cuInit(0));
    OK(cuDeviceGet(&device, 0));
    OK(cuDeviceGetName(name, sizeof name, device));
    OK(cuCtxCreate(&ctx, 0, device));
    for (int op = 0; op < OPS; ++op) {
        char path[4096], entry[64];
        size_t size;
        void *module;
        snprintf(path, sizeof path, "%s/%s_gpu.ptx", artifacts, op_names[op]);
        snprintf(entry, sizeof entry, "paint_%s_rgba8_gpu", op_names[op]);
        uint8_t *text = read_file(path, &size);
        OK(cuModuleLoadData(&module, text));
        OK(cuModuleGetFunction(&kernels[op], module, entry));
        free(text);
    }
    OK(cuMemAlloc(&framebuffer, fb_words * 4));
    images = upload(s->images, (size_t)s->image_len * 4);
    masks = upload(s->masks, ((size_t)s->mask_len + 3) / 4 * 4);
    cmds = upload(s->cmds, s->cmd_count * sizeof(PaintCmd));
    return name;
}

static void target_write(const uint32_t *fb, size_t words) { OK(cuMemcpyHtoD(framebuffer, fb, words * 4)); }
static void target_read(uint32_t *fb, size_t words) { OK(cuMemcpyDtoH(fb, framebuffer, words * 4)); }

// Launches on one stream run in order, each after the last has finished.
static void target_draw(const Scene *s, uint32_t first, uint32_t count) {
    ptr dst = framebuffer + CANARIES * 4;
    uint64_t dst_len = (uint64_t)s->width * s->height, one = 1;
    uint64_t image_len = s->image_len, mask_len = ((uint64_t)s->mask_len + 3) / 4;
    for (uint32_t i = first; i < first + count; ++i) {
        uint32_t op = s->cmds[i].op - 1, rows = gpu_rows(&s->cmds[i]);
        ptr cmd = cmds + i * sizeof(PaintCmd);
        MUST(op < OPS);
        if (!rows) continue;
        void *plain[] = { &dst, &dst_len, &cmd, &one };
        void *image[] = { &dst, &dst_len, &images, &image_len, &cmd, &one };
        void *glyph[] = { &dst, &dst_len, &masks, &mask_len, &cmd, &one };
        void **params = op == BLEND_OVER ? image : op == GLYPH_BLIT ? glyph : plain;
        OK(cuLaunchKernel(kernels[op], rows, 1, 1, 256, 1, 1, 0, NULL, params, NULL));
    }
    OK(cuCtxSynchronize());
}
