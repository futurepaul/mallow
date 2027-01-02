// Runs Mallow-compiled Metal kernels (compiled with -fno-fast-math -ffp-contract=off
// into raytracer.metallib) on Apple silicon GPU.
// Usage: host_metal <artifact_dir> <num_frames> <ulp_nudge:0|1> <hashes.txt> [frames.rgba]
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include "scene.h"

int main(int argc, char **argv) {
    MUST(argc >= 5);
    const char *dir = argv[1];
    uint32_t num_frames = (uint32_t)strtoul(argv[2], NULL, 10);
    int ulp_nudge = atoi(argv[3]);
    FILE *hf = fopen(argv[4], "w");
    MUST(hf != NULL);
    FILE *rf = (argc >= 6 && argv[5][0]) ? fopen(argv[5], "wb") : NULL;
    if (argc >= 6 && argv[5][0]) MUST(rf != NULL);

    @autoreleasepool {
        NSError *err = nil;
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        MUST(dev != nil);
        id<MTLCommandQueue> queue = [dev newCommandQueue];
        NSString *path = [NSString stringWithFormat:@"%s/raytracer.metallib", dir];
        id<MTLLibrary> lib = [dev newLibraryWithURL:[NSURL fileURLWithPath:path] error:&err];
        if (!lib) { NSLog(@"%@", err); exit(1); }

        id<MTLComputePipelineState> p_phys = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"physics_step_gpu"] error:&err];
        if (!p_phys) { NSLog(@"%@", err); exit(1); }
        id<MTLComputePipelineState> p_prim = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"rt_primary_gpu"] error:&err];
        if (!p_prim) { NSLog(@"%@", err); exit(1); }
        id<MTLComputePipelineState> p_refl = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"rt_reflect_gpu"] error:&err];
        if (!p_refl) { NSLog(@"%@", err); exit(1); }
        id<MTLComputePipelineState> p_pack = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"rt_pack_gpu"] error:&err];
        if (!p_pack) { NSLog(@"%@", err); exit(1); }

        id<MTLBuffer> b_sph = [dev newBufferWithLength:RT_NUM_SPHERES * RT_SPHERE_FLOATS * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_u2f = [dev newBufferWithLength:RT_U2F_LEN * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_hits = [dev newBufferWithLength:(size_t)RT_PIXELS * RT_HIT_FLOATS * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> b_fb = [dev newBufferWithLength:(size_t)RT_PIXELS * 4 options:MTLResourceStorageModeShared];
        MUST(b_sph && b_u2f && b_hits && b_fb);

        rt_init_spheres((float *)b_sph.contents, ulp_nudge);
        rt_init_u2f((float *)b_u2f.contents);

        uint32_t len_sph = RT_NUM_SPHERES, len_u2f = RT_U2F_LEN, len_hits = RT_PIXELS, len_fb = RT_PIXELS;
        float nz = rt_neg_zero();
        struct { uint32_t w, h; float wf, hf, nz; } prim_u = { RT_WIDTH, RT_HEIGHT, (float)RT_WIDTH, (float)RT_HEIGHT, nz };
        struct { uint32_t total_px; float nz; } refl_u = { RT_PIXELS, nz };
        uint32_t total_px = RT_PIXELS;
        NSUInteger grid_px = (RT_PIXELS + 255u) / 256u;

        Sha256 all_sha;
        sha256_init(&all_sha);

        for (uint32_t fr = 0; fr < num_frames; ++fr) {
            @autoreleasepool {
                id<MTLCommandBuffer> cb = [queue commandBuffer];
                id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];

                if (fr > 0) {
                    [enc setComputePipelineState:p_phys];
                    [enc setBuffer:b_sph offset:0 atIndex:0];
                    [enc setBytes:&len_sph length:4 atIndex:1];
                    [enc setBytes:&nz length:4 atIndex:2];
                    for (uint32_t s = 0; s < RT_SUBSTEPS; ++s) {
                        [enc dispatchThreadgroups:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(1, 1, 1)];
                    }
                }

                [enc setComputePipelineState:p_prim];
                [enc setBuffer:b_hits offset:0 atIndex:0];
                [enc setBuffer:b_sph offset:0 atIndex:1];
                [enc setBuffer:b_u2f offset:0 atIndex:2];
                [enc setBytes:&len_hits length:4 atIndex:3];
                [enc setBytes:&len_sph length:4 atIndex:4];
                [enc setBytes:&len_u2f length:4 atIndex:5];
                [enc setBytes:&prim_u length:sizeof(prim_u) atIndex:6];
                [enc dispatchThreadgroups:MTLSizeMake(grid_px, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];

                [enc setComputePipelineState:p_refl];
                [enc setBuffer:b_hits offset:0 atIndex:0];
                [enc setBuffer:b_sph offset:0 atIndex:1];
                [enc setBuffer:b_u2f offset:0 atIndex:2];
                [enc setBytes:&len_hits length:4 atIndex:3];
                [enc setBytes:&len_sph length:4 atIndex:4];
                [enc setBytes:&len_u2f length:4 atIndex:5];
                [enc setBytes:&refl_u length:sizeof(refl_u) atIndex:6];
                [enc dispatchThreadgroups:MTLSizeMake(grid_px, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];

                [enc setComputePipelineState:p_pack];
                [enc setBuffer:b_fb offset:0 atIndex:0];
                [enc setBuffer:b_hits offset:0 atIndex:1];
                [enc setBuffer:b_u2f offset:0 atIndex:2];
                [enc setBytes:&len_fb length:4 atIndex:3];
                [enc setBytes:&len_hits length:4 atIndex:4];
                [enc setBytes:&len_u2f length:4 atIndex:5];
                [enc setBytes:&total_px length:4 atIndex:6];
                [enc dispatchThreadgroups:MTLSizeMake(grid_px, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];

                [enc endEncoding];
                [cb commit];
                [cb waitUntilCompleted];
                if (cb.status != MTLCommandBufferStatusCompleted) { NSLog(@"%@", cb.error); exit(1); }

                char fhex[65], phex[65];
                sha256_bytes_hex(b_fb.contents, (size_t)RT_PIXELS * 4, fhex);
                sha256_bytes_hex(b_sph.contents, RT_NUM_SPHERES * RT_SPHERE_FLOATS * 4, phex);
                sha256_update(&all_sha, b_fb.contents, (size_t)RT_PIXELS * 4);
                fprintf(hf, "%03u %s %s\n", fr, fhex, phex);
                if (rf) MUST(fwrite(b_fb.contents, 4, RT_PIXELS, rf) == RT_PIXELS);
            }
        }

        char all_hex[65];
        sha256_hex(&all_sha, all_hex);
        fprintf(hf, "ALL %s\n", all_hex);
        fprintf(stderr, "Metal device: %s\n", dev.name.UTF8String);
    }
    fclose(hf);
    if (rf) fclose(rf);
    return 0;
}
