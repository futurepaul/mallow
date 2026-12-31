// Runs the Metal kernels, all in one ARTIFACT_DIR/paint.metallib.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include "host.h"

static id<MTLDevice> device;
static id<MTLCommandQueue> queue;
static id<MTLComputePipelineState> pipelines[OPS];
static id<MTLBuffer> framebuffer, images, masks, cmds;

static id<MTLBuffer> upload(const void *data, size_t bytes) {
    id<MTLBuffer> b = [device newBufferWithLength:bytes ? bytes : 4 options:MTLResourceStorageModeShared];
    MUST(b);
    memcpy(b.contents, data, bytes);
    return b;
}

static const char *target_open(const Scene *s, size_t fb_words, const char *artifacts) {
    NSError *error = nil;
    device = MTLCreateSystemDefaultDevice();
    MUST(device);
    queue = [device newCommandQueue];
    NSString *path = [NSString stringWithFormat:@"%s/paint.metallib", artifacts];
    id<MTLLibrary> library = [device newLibraryWithURL:[NSURL fileURLWithPath:path] error:&error];
    if (!library) { NSLog(@"%@", error); exit(1); }
    for (int op = 0; op < OPS; ++op) {
        id<MTLFunction> fn = [library newFunctionWithName:[NSString stringWithFormat:@"paint_%s_rgba8_gpu", op_names[op]]];
        MUST(fn);
        pipelines[op] = [device newComputePipelineStateWithFunction:fn error:&error];
        if (!pipelines[op]) { NSLog(@"%@", error); exit(1); }
        MUST(pipelines[op].maxTotalThreadsPerThreadgroup >= 256);
    }
    framebuffer = [device newBufferWithLength:fb_words * 4 options:MTLResourceStorageModeShared];
    MUST(framebuffer);
    images = upload(s->images, (size_t)s->image_len * 4);
    masks = upload(s->masks, ((size_t)s->mask_len + 3) / 4 * 4);
    cmds = upload(s->cmds, s->cmd_count * sizeof(PaintCmd));
    return strdup(device.name.UTF8String);
}

static void target_write(const uint32_t *fb, size_t words) { memcpy(framebuffer.contents, fb, words * 4); }
static void target_read(uint32_t *fb, size_t words) { memcpy(fb, framebuffer.contents, words * 4); }

// Buffers take slots 0..n-1 in parameter order, their u32 element counts n..2n-1.
// A serial encoder finishes each dispatch before it starts the next.
static void target_draw(const Scene *s, uint32_t first, uint32_t count) {
    @autoreleasepool {
        id<MTLCommandBuffer> commands = [queue commandBuffer];
        id<MTLComputeCommandEncoder> encoder = [commands computeCommandEncoder];
        uint32_t dst_len = s->width * s->height, mask_words = (s->mask_len + 3) / 4, one = 1;
        for (uint32_t i = first; i < first + count; ++i) {
            uint32_t op = s->cmds[i].op - 1, rows = gpu_rows(&s->cmds[i]);
            MUST(op < OPS);
            if (!rows) continue;
            BOOL source = op == BLEND_OVER || op == GLYPH_BLIT;
            NSUInteger n = source ? 3 : 2;
            [encoder setComputePipelineState:pipelines[op]];
            [encoder setBuffer:framebuffer offset:CANARIES * 4 atIndex:0];
            [encoder setBytes:&dst_len length:4 atIndex:n];
            if (source) {
                [encoder setBuffer:op == GLYPH_BLIT ? masks : images offset:0 atIndex:1];
                [encoder setBytes:op == GLYPH_BLIT ? &mask_words : &s->image_len length:4 atIndex:n + 1];
            }
            [encoder setBuffer:cmds offset:i * sizeof(PaintCmd) atIndex:n - 1];
            [encoder setBytes:&one length:4 atIndex:2 * n - 1];
            [encoder dispatchThreadgroups:MTLSizeMake(rows, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
        }
        [encoder endEncoding];
        [commands commit];
        [commands waitUntilCompleted];
        if (commands.status != MTLCommandBufferStatusCompleted) { NSLog(@"%@", commands.error); exit(1); }
    }
}
