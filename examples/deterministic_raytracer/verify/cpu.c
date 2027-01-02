// Runs Mallow-compiled physics_cpu + raytracer_cpu on native CPU
// (x86-64 ELF64 on Linux, ARM64 Mach-O on Apple silicon).
// Usage: host_cpu <num_frames> <ulp_nudge:0|1> <hashes.txt> [frames.rgba]
#include "scene.h"

extern void physics_step(float *ptr_spheres, size_t len_spheres, float arg_nz);
extern void rt_primary(float *ptr_hits, size_t len_hits, const float *ptr_spheres, size_t len_spheres,
                       const float *ptr_u2f, size_t len_u2f, uint32_t width, uint32_t height,
                       float wf, float hf, float nz);
extern void rt_reflect(float *ptr_hits, size_t len_hits, const float *ptr_spheres, size_t len_spheres,
                       uint32_t total_px, float nz);
extern void rt_pack(uint32_t *ptr_fb, size_t len_fb, const float *ptr_hits, size_t len_hits,
                    uint32_t total_px);

int main(int argc, char **argv) {
    MUST(argc >= 4);
    uint32_t num_frames = (uint32_t)strtoul(argv[1], NULL, 10);
    int ulp_nudge = atoi(argv[2]);
    FILE *hf = fopen(argv[3], "w");
    MUST(hf != NULL);
    FILE *rf = (argc >= 5 && argv[4][0]) ? fopen(argv[4], "wb") : NULL;
    if (argc >= 5 && argv[4][0]) MUST(rf != NULL);

    float spheres[RT_NUM_SPHERES * RT_SPHERE_FLOATS];
    float u2f[RT_U2F_LEN];
    rt_init_spheres(spheres, ulp_nudge);
    rt_init_u2f(u2f);

    float *hits = (float *)calloc((size_t)RT_PIXELS * RT_HIT_FLOATS, sizeof(float));
    uint32_t *fb = (uint32_t *)calloc(RT_PIXELS, sizeof(uint32_t));
    MUST(hits && fb);

    float nz = rt_neg_zero();
    Sha256 all_sha;
    sha256_init(&all_sha);

    for (uint32_t fr = 0; fr < num_frames; ++fr) {
        if (fr > 0) {
            for (uint32_t s = 0; s < RT_SUBSTEPS; ++s) {
                physics_step(spheres, RT_NUM_SPHERES * RT_SPHERE_FLOATS, nz);
            }
        }
        rt_primary(hits, (size_t)RT_PIXELS * RT_HIT_FLOATS, spheres, RT_NUM_SPHERES * RT_SPHERE_FLOATS,
                   u2f, RT_U2F_LEN, RT_WIDTH, RT_HEIGHT, (float)RT_WIDTH, (float)RT_HEIGHT, nz);
        rt_reflect(hits, (size_t)RT_PIXELS * RT_HIT_FLOATS, spheres, RT_NUM_SPHERES * RT_SPHERE_FLOATS,
                   RT_PIXELS, nz);
        rt_pack(fb, RT_PIXELS, hits, (size_t)RT_PIXELS * RT_HIT_FLOATS, RT_PIXELS);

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
    fclose(hf);
    if (rf) fclose(rf);
    free(hits);
    free(fb);
    return 0;
}
