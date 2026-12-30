#ifndef MW_WEBGPU_HOST_H_
#define MW_WEBGPU_HOST_H_

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/*
 * Native wgpu-native v29.0.1.1 WebGPU Host C ABI
 *
 * Designed for direct FFI invocation from Blood v0.0.26 `extern service`
 * as well as native C/C++ hosts (e.g. Malssemblium Wayland shell).
 * All exported symbols are strictly prefixed with `mw_wgpu_host_` to prevent
 * symbol collisions when linked alongside other rendering modules.
 */

/*
 * Initialize a WGPUInstance, request a high-performance Vulkan WGPUAdapter
 * (falling back to any available backend if Vulkan is absent), and create a
 * WGPUDevice + WGPUQueue.
 *
 * Returns an opaque non-zero handle on success, or 0 on failure.
 */
uint64_t mw_wgpu_host_create(void);

/*
 * Copy the active GPU adapter name (UTF-8, NUL-terminated) into `out_buf`
 * (up to `out_cap` bytes including NUL).
 *
 * Returns the full length of the adapter name (excluding NUL), or 0 if `host`
 * is invalid. Pass `out_buf = NULL` or `out_cap = 0` to query required length.
 */
uint64_t mw_wgpu_host_adapter_name(uint64_t host, uint8_t *out_buf, uint64_t out_cap);

/*
 * Convenience C accessor returning a NUL-terminated adapter name string owned
 * by `host`, or "" if `host` is 0.
 */
const char *mw_wgpu_host_adapter_cstr(uint64_t host);

/*
 * Return the most recent error message recorded on `host`, or "" if none.
 */
const char *mw_wgpu_host_last_error(uint64_t host);

/*
 * Compile an arbitrary WGSL @compute shader module and create a WGPUComputePipeline.
 *
 * - `wgsl_ptr`, `wgsl_len`: UTF-8 WGSL shader source bytes.
 * - `entry_ptr`, `entry_len`: Entry point function name (defaults to "main" if NULL/0).
 *
 * Returns an opaque non-zero pipeline handle on success, or 0 on validation/compile failure.
 */
uint64_t mw_wgpu_host_compile_compute(
    uint64_t host,
    const uint8_t *wgsl_ptr,
    uint64_t wgsl_len,
    const uint8_t *entry_ptr,
    uint64_t entry_len
);

/*
 * Dispatch the compiled raytracer compute pipeline at (width x height),
 * upload the 48-byte Params uniform buffer, execute (ceil(w/16), ceil(h/16), 1)
 * workgroups on the GPU, and read back the packed RGBA8888 framebuffer into
 * `out_rgba` using reusable persistent GPU storage + staging buffers.
 *
 * - `out_pixels`: capacity of `out_rgba` in uint32_t pixels (must be >= width * height).
 * - `out_gpu_ms`: optional pointer receiving elapsed GPU dispatch+readback time in ms.
 *
 * Returns 0 on success, or a negative error code on failure.
 */
int32_t mw_wgpu_host_dispatch_raytracer(
    uint64_t host,
    uint64_t pipe,
    uint32_t width,
    uint32_t height,
    uint32_t tick,
    float cam_x,
    float cam_y,
    float cam_z,
    float yaw,
    float pitch,
    uint32_t *out_rgba,
    uint64_t out_pixels,
    double *out_gpu_ms
);

/*
 * Write a packed RGBA8888 framebuffer (r | (g << 8) | (b << 16) | (a << 24))
 * to a PNG file via libpng16.
 *
 * Returns 0 on success, or a negative error code on failure.
 */
int32_t mw_wgpu_host_save_png(
    const char *path,
    const uint32_t *rgba,
    uint32_t width,
    uint32_t height
);

/*
 * Destroy a compute pipeline created by `mw_wgpu_host_compile_compute`.
 * Safe to call with 0.
 */
void mw_wgpu_host_destroy_pipeline(uint64_t pipe);

/*
 * Destroy the host runtime, cached GPU buffers, device, adapter, and instance.
 * Safe to call with 0.
 */
void mw_wgpu_host_destroy(uint64_t host);

#ifdef __cplusplus
}
#endif

#endif /* MW_WEBGPU_HOST_H_ */
