#ifndef MW_WAYLAND_WGPU_WINDOW_H_
#define MW_WAYLAND_WGPU_WINDOW_H_

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/*
 * Native Switchblade-stack Wayland + xdg-shell + xkbcommon + wgpu-native v29.0.1.1
 * window presenter & POSIX TCP HTTP/1.1 transport helper for Malssemblium.
 *
 * All exported symbols are strictly prefixed with `mw_win_` or `mw_net_` to
 * prevent collisions with `mw_webgpu_host.c` and Mallow kernels.
 */

/* Exact 64-byte ABI-stable event snapshot passed from C to Blood v0.0.26. */
typedef struct MwWinEvents {
    uint32_t width;
    uint32_t height;
    uint32_t resized;
    uint32_t should_close;
    uint32_t reload_requested;
    uint32_t pointer_down;
    float pointer_x;
    float pointer_y;
    float drag_dx;
    float drag_dy;
    float move_x;
    float move_z;
    float move_y;
    uint32_t clicked;
    float click_x;
    float click_y;
} MwWinEvents;

/*
 * Open a Wayland xdg_toplevel window and configure a Vulkan/wgpu-native swapchain
 * with a full-screen RGBA8888 texture blit render pipeline.
 *
 * Returns an opaque non-zero handle on success, or 0 on failure (e.g. no Wayland display).
 */
uint64_t mw_win_create(const char *title, uint32_t width, uint32_t height);

/*
 * Poll pending Wayland input/window events without blocking and fill `out_ev`.
 * Resets per-frame deltas (drag_dx/dy, resized, reload_requested, clicked).
 *
 * Returns 0 on success, or negative error code if the connection was lost.
 */
int32_t mw_win_poll_events(uint64_t win, MwWinEvents *out_ev);

/*
 * Upload a packed RGBA8888 CPU/WebGPU composited framebuffer (`width * height` u32s,
 * byte layout [R, G, B, A]) to the GPU texture and present it to the Wayland surface.
 *
 * Returns 0 on success, or negative error code on failure.
 */
int32_t mw_win_present_rgba(
    uint64_t win,
    const uint32_t *rgba,
    uint32_t width,
    uint32_t height
);

/*
 * Destroy the wgpu-native swapchain/device/instance and disconnect from Wayland.
 * Safe to call with 0.
 */
void mw_win_destroy(uint64_t win);

/*
 * Perform an HTTP/1.1 GET over POSIX TCP to `host:port` for `path`, writing the
 * complete raw HTTP/1.1 wire response (status line + headers + CRLFCRLF + body)
 * into `out_buf` (up to `out_cap` bytes) so Mallow `net_http.mlw` can parse it.
 *
 * Returns total bytes received (>= 0) on success, or a negative error code.
 */
int64_t mw_net_http_get(
    const char *host,
    uint32_t port,
    const char *path,
    uint8_t *out_buf,
    uint64_t out_cap
);

#ifdef __cplusplus
}
#endif

#endif /* MW_WAYLAND_WGPU_WINDOW_H_ */
