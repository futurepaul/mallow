// Runs Mallow-compiled PTX kernels (physics + rt_primary + rt_reflect + rt_pack)
// directly through libcuda.so.1 (no CUDA SDK needed).
// Usage: host_cuda <artifact_dir> <num_frames> <ulp_nudge:0|1> <hashes.txt> [frames.rgba]
#include "scene.h"
#include <dlfcn.h>

typedef unsigned long long cu_ptr;
#define CU(f, ...) static int (*f)(__VA_ARGS__)
CU(cuInit, unsigned);
CU(cuDeviceGet, int *, int);
CU(cuDeviceGetName, char *, int, int);
CU(cuCtxCreate, void **, unsigned, int);
CU(cuCtxSynchronize, void);
CU(cuModuleLoadData, void **, const void *);
CU(cuModuleGetFunction, void **, void *, const char *);
CU(cuMemAlloc, cu_ptr *, size_t);
CU(cuMemcpyHtoD, cu_ptr, const void *, size_t);
CU(cuMemcpyDtoH, void *, cu_ptr, size_t);
CU(cuLaunchKernel, void *, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, void *, void **, void **);

#define OK(call) MUST((call) == 0)

static void *load_fn(const char *dir, const char *file, const char *entry) {
    char path[4096];
    snprintf(path, sizeof(path), "%s/%s", dir, file);
    size_t sz;
    uint8_t *txt = rt_read_file(path, &sz);
    void *mod = NULL, *fn = NULL;
    OK(cuModuleLoadData(&mod, txt));
    OK(cuModuleGetFunction(&fn, mod, entry));
    free(txt);
    return fn;
}

int main(int argc, char **argv) {
    MUST(argc >= 5);
    const char *dir = argv[1];
    uint32_t num_frames = (uint32_t)strtoul(argv[2], NULL, 10);
    int ulp_nudge = atoi(argv[3]);
    FILE *hf = fopen(argv[4], "w");
    MUST(hf != NULL);
    FILE *rf = (argc >= 6 && argv[5][0]) ? fopen(argv[5], "wb") : NULL;
    if (argc >= 6 && argv[5][0]) MUST(rf != NULL);

    void *lib = dlopen("libcuda.so.1", RTLD_NOW | RTLD_LOCAL);
    MUST(lib != NULL);
#define LOAD(f, sym) *(void **)&f = dlsym(lib, sym); MUST(f != NULL)
    LOAD(cuInit, "cuInit"); LOAD(cuDeviceGet, "cuDeviceGet"); LOAD(cuDeviceGetName, "cuDeviceGetName");
    LOAD(cuCtxCreate, "cuCtxCreate_v2"); LOAD(cuCtxSynchronize, "cuCtxSynchronize");
    LOAD(cuModuleLoadData, "cuModuleLoadData"); LOAD(cuModuleGetFunction, "cuModuleGetFunction");
    LOAD(cuMemAlloc, "cuMemAlloc_v2"); LOAD(cuMemcpyHtoD, "cuMemcpyHtoD_v2");
    LOAD(cuMemcpyDtoH, "cuMemcpyDtoH_v2"); LOAD(cuLaunchKernel, "cuLaunchKernel");

    int dev = 0; void *ctx = NULL;
    char dev_name[128] = {0};
    OK(cuInit(0));
    OK(cuDeviceGet(&dev, 0));
    OK(cuDeviceGetName(dev_name, sizeof(dev_name), dev));
    OK(cuCtxCreate(&ctx, 0, dev));

    void *fn_phys = load_fn(dir, "physics.ptx", "physics_step_gpu");
    void *fn_prim = load_fn(dir, "rt_primary.ptx", "rt_primary_gpu");
    void *fn_refl = load_fn(dir, "rt_reflect.ptx", "rt_reflect_gpu");
    void *fn_pack = load_fn(dir, "rt_pack.ptx", "rt_pack_gpu");

    float spheres[RT_NUM_SPHERES * RT_SPHERE_FLOATS];
    float u2f[RT_U2F_LEN];
    rt_init_spheres(spheres, ulp_nudge);
    rt_init_u2f(u2f);

    cu_ptr d_sph = 0, d_u2f = 0, d_hits = 0, d_fb = 0;
    OK(cuMemAlloc(&d_sph, sizeof(spheres)));
    OK(cuMemAlloc(&d_u2f, sizeof(u2f)));
    OK(cuMemAlloc(&d_hits, (size_t)RT_PIXELS * RT_HIT_FLOATS * 4));
    OK(cuMemAlloc(&d_fb, (size_t)RT_PIXELS * 4));
    OK(cuMemcpyHtoD(d_sph, spheres, sizeof(spheres)));
    OK(cuMemcpyHtoD(d_u2f, u2f, sizeof(u2f)));

    uint32_t *fb = (uint32_t *)malloc((size_t)RT_PIXELS * 4);
    MUST(fb != NULL);

    uint64_t len_sph = RT_NUM_SPHERES, len_u2f = RT_U2F_LEN, len_hits = RT_PIXELS, len_fb = RT_PIXELS;
    uint32_t w = RT_WIDTH, h = RT_HEIGHT, total_px = RT_PIXELS;
    float wf = (float)RT_WIDTH, hf_v = (float)RT_HEIGHT, nz = rt_neg_zero();
    unsigned grid_px = (RT_PIXELS + 255u) / 256u;

    void *p_phys[] = { &d_sph, &len_sph, &nz };
    void *p_prim[] = { &d_hits, &len_hits, &d_sph, &len_sph, &d_u2f, &len_u2f, &w, &h, &wf, &hf_v, &nz };
    void *p_refl[] = { &d_hits, &len_hits, &d_sph, &len_sph, &d_u2f, &len_u2f, &total_px, &nz };
    void *p_pack[] = { &d_fb, &len_fb, &d_hits, &len_hits, &d_u2f, &len_u2f, &total_px };

    Sha256 all_sha;
    sha256_init(&all_sha);

    for (uint32_t fr = 0; fr < num_frames; ++fr) {
        if (fr > 0) {
            for (uint32_t s = 0; s < RT_SUBSTEPS; ++s) {
                OK(cuLaunchKernel(fn_phys, 1, 1, 1, 1, 1, 1, 0, NULL, p_phys, NULL));
            }
        }
        OK(cuLaunchKernel(fn_prim, grid_px, 1, 1, 256, 1, 1, 0, NULL, p_prim, NULL));
        OK(cuLaunchKernel(fn_refl, grid_px, 1, 1, 256, 1, 1, 0, NULL, p_refl, NULL));
        OK(cuLaunchKernel(fn_pack, grid_px, 1, 1, 256, 1, 1, 0, NULL, p_pack, NULL));
        OK(cuCtxSynchronize());
        OK(cuMemcpyDtoH(fb, d_fb, (size_t)RT_PIXELS * 4));
        OK(cuMemcpyDtoH(spheres, d_sph, sizeof(spheres)));

        char fhex[65], phex[65];
        sha256_bytes_hex(fb, (size_t)RT_PIXELS * 4, fhex);
        sha256_bytes_hex(spheres, sizeof(spheres), phex);
        sha256_update(&all_sha, fb, (size_t)RT_PIXELS * 4);
        fprintf(hf, "%03u %s %s\n", fr, fhex, phex);
        if (rf) MUST(fwrite(fb, 4, RT_PIXELS, rf) == RT_PIXELS);
    }

    char all_hex[65];
    sha256_hex(&all_sha, all_hex);
    fprintf(hf, "ALL %s\n", all_hex);
    fprintf(stderr, "CUDA device: %s\n", dev_name);
    fclose(hf);
    if (rf) fclose(rf);
    free(fb);
    return 0;
}
