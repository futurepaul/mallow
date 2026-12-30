#define _POSIX_C_SOURCE 200809L

#include "mw_wayland_wgpu_window.h"

#include <arpa/inet.h>
#include <errno.h>
#include <netdb.h>
#include <poll.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/types.h>
#include <unistd.h>

#include <wayland-client.h>
#include <xkbcommon/xkbcommon.h>
#include <xkbcommon/xkbcommon-keysyms.h>

#include "xdg-shell-client-protocol.h"

#include <webgpu/webgpu.h>
#include <webgpu/wgpu.h>

_Static_assert(sizeof(MwWinEvents) == 64, "MwWinEvents must be exactly 64 bytes");

/* Linux evdev BTN_LEFT */
#define MW_BTN_LEFT 0x110u

/* Full-screen RGBA8888 texture blit WGSL shader (zero vertex buffers) */
static const char MW_WIN_BLIT_WGSL[] =
    "struct VsOut {\n"
    "    @builtin(position) pos: vec4<f32>,\n"
    "    @location(0) uv: vec2<f32>,\n"
    "};\n"
    "@vertex\n"
    "fn vs_main(@builtin(vertex_index) vid: u32) -> VsOut {\n"
    "    var positions = array<vec2<f32>, 3>(\n"
    "        vec2<f32>(-1.0, -3.0),\n"
    "        vec2<f32>( 3.0,  1.0),\n"
    "        vec2<f32>(-1.0,  1.0)\n"
    "    );\n"
    "    var uvs = array<vec2<f32>, 3>(\n"
    "        vec2<f32>(0.0, 2.0),\n"
    "        vec2<f32>(2.0, 0.0),\n"
    "        vec2<f32>(0.0, 0.0)\n"
    "    );\n"
    "    var out: VsOut;\n"
    "    out.pos = vec4<f32>(positions[vid], 0.0, 1.0);\n"
    "    out.uv = uvs[vid];\n"
    "    return out;\n"
    "}\n"
    "@group(0) @binding(0) var fb_tex: texture_2d<f32>;\n"
    "@group(0) @binding(1) var fb_smp: sampler;\n"
    "@fragment\n"
    "fn fs_main(in: VsOut) -> @location(0) vec4<f32> {\n"
    "    return textureSample(fb_tex, fb_smp, in.uv);\n"
    "}\n";

typedef struct MwWaylandWgpuWindow {
    /* Wayland objects */
    struct wl_display *display;
    struct wl_registry *registry;
    struct wl_compositor *compositor;
    struct xdg_wm_base *wm_base;
    struct wl_seat *seat;
    struct wl_pointer *pointer;
    struct wl_keyboard *keyboard;
    struct wl_surface *surface;
    struct xdg_surface *xdg_surface;
    struct xdg_toplevel *xdg_toplevel;

    /* xkbcommon state */
    struct xkb_context *xkb_ctx;
    struct xkb_keymap *xkb_keymap;
    struct xkb_state *xkb_state;

    /* Window geometry & event state */
    uint32_t width;
    uint32_t height;
    uint32_t pending_w;
    uint32_t pending_h;
    bool configured;
    bool needs_reconfigure;
    bool resized;
    bool should_close;
    bool reload_requested;

    bool pointer_down;
    bool have_pointer;
    float pointer_x;
    float pointer_y;
    float drag_dx;
    float drag_dy;
    bool clicked;
    float click_x;
    float click_y;

    bool key_w;
    bool key_s;
    bool key_a;
    bool key_d;
    bool key_q;
    bool key_e;

    /* wgpu-native objects */
    WGPUInstance instance;
    WGPUSurface wgpu_surface;
    WGPUAdapter adapter;
    WGPUDevice device;
    WGPUQueue queue;
    WGPUTextureFormat surface_format;
    WGPUShaderModule blit_shader;
    WGPURenderPipeline blit_pipeline;
    WGPUBindGroupLayout blit_bgl0;
    WGPUSampler sampler;
    WGPUTexture upload_tex;
    WGPUTextureView upload_view;
    WGPUBindGroup upload_bg;
    uint32_t tex_w;
    uint32_t tex_h;
} MwWaylandWgpuWindow;

/* ---- Async WebGPU callback state ---- */

typedef struct MwWinAdapterReq {
    bool done;
    WGPURequestAdapterStatus status;
    WGPUAdapter adapter;
} MwWinAdapterReq;

static void mw_win_on_adapter(
    WGPURequestAdapterStatus status,
    WGPUAdapter adapter,
    WGPUStringView message,
    void *userdata1,
    void *userdata2
) {
    (void)message;
    (void)userdata2;
    MwWinAdapterReq *r = (MwWinAdapterReq *)userdata1;
    r->status = status;
    r->adapter = adapter;
    r->done = true;
}

typedef struct MwWinDeviceReq {
    bool done;
    WGPURequestDeviceStatus status;
    WGPUDevice device;
} MwWinDeviceReq;

static void mw_win_on_device(
    WGPURequestDeviceStatus status,
    WGPUDevice device,
    WGPUStringView message,
    void *userdata1,
    void *userdata2
) {
    (void)message;
    (void)userdata2;
    MwWinDeviceReq *r = (MwWinDeviceReq *)userdata1;
    r->status = status;
    r->device = device;
    r->done = true;
}

static void mw_win_on_uncaptured_error(
    WGPUDevice const *device,
    WGPUErrorType type,
    WGPUStringView message,
    void *userdata1,
    void *userdata2
) {
    (void)device;
    (void)userdata1;
    (void)userdata2;
    size_t len = (message.data && message.length != WGPU_STRLEN) ? message.length : 0;
    if (message.data && message.length == WGPU_STRLEN) {
        len = strlen(message.data);
    }
    fprintf(
        stderr,
        "[mw_wayland_wgpu_window] WebGPU error (%d): %.*s\n",
        (int)type,
        (int)len,
        message.data ? message.data : ""
    );
}

/* ---- Wayland listeners ---- */

static void mw_xdg_wm_base_ping(void *data, struct xdg_wm_base *wm_base, uint32_t serial) {
    (void)data;
    xdg_wm_base_pong(wm_base, serial);
}

static const struct xdg_wm_base_listener mw_xdg_wm_base_listener = {
    .ping = mw_xdg_wm_base_ping,
};

static void mw_xdg_surface_configure(
    void *data,
    struct xdg_surface *xdg_surface,
    uint32_t serial
) {
    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)data;
    xdg_surface_ack_configure(xdg_surface, serial);
    if (w->pending_w > 0 && w->pending_h > 0) {
        if (w->pending_w != w->width || w->pending_h != w->height) {
            w->width = w->pending_w;
            w->height = w->pending_h;
            w->needs_reconfigure = true;
            w->resized = true;
        }
        w->pending_w = 0;
        w->pending_h = 0;
    }
    w->configured = true;
}

static const struct xdg_surface_listener mw_xdg_surface_listener = {
    .configure = mw_xdg_surface_configure,
};

static void mw_xdg_toplevel_configure(
    void *data,
    struct xdg_toplevel *toplevel,
    int32_t width,
    int32_t height,
    struct wl_array *states
) {
    (void)toplevel;
    (void)states;
    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)data;
    if (width > 0 && height > 0) {
        w->pending_w = (uint32_t)width;
        w->pending_h = (uint32_t)height;
    }
}

static void mw_xdg_toplevel_close(void *data, struct xdg_toplevel *toplevel) {
    (void)toplevel;
    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)data;
    w->should_close = true;
}

static void mw_xdg_toplevel_configure_bounds(
    void *data,
    struct xdg_toplevel *toplevel,
    int32_t width,
    int32_t height
) {
    (void)data;
    (void)toplevel;
    (void)width;
    (void)height;
}

static void mw_xdg_toplevel_wm_capabilities(
    void *data,
    struct xdg_toplevel *toplevel,
    struct wl_array *capabilities
) {
    (void)data;
    (void)toplevel;
    (void)capabilities;
}

static const struct xdg_toplevel_listener mw_xdg_toplevel_listener = {
    .configure = mw_xdg_toplevel_configure,
    .close = mw_xdg_toplevel_close,
    .configure_bounds = mw_xdg_toplevel_configure_bounds,
    .wm_capabilities = mw_xdg_toplevel_wm_capabilities,
};

/* Pointer events */

static void mw_ptr_enter(
    void *data,
    struct wl_pointer *pointer,
    uint32_t serial,
    struct wl_surface *surface,
    wl_fixed_t sx,
    wl_fixed_t sy
) {
    (void)pointer;
    (void)serial;
    (void)surface;
    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)data;
    w->pointer_x = (float)wl_fixed_to_double(sx);
    w->pointer_y = (float)wl_fixed_to_double(sy);
    w->have_pointer = true;
}

static void mw_ptr_leave(
    void *data,
    struct wl_pointer *pointer,
    uint32_t serial,
    struct wl_surface *surface
) {
    (void)pointer;
    (void)serial;
    (void)surface;
    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)data;
    w->pointer_down = false;
    w->have_pointer = false;
}

static void mw_ptr_motion(
    void *data,
    struct wl_pointer *pointer,
    uint32_t time,
    wl_fixed_t sx,
    wl_fixed_t sy
) {
    (void)pointer;
    (void)time;
    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)data;
    float nx = (float)wl_fixed_to_double(sx);
    float ny = (float)wl_fixed_to_double(sy);
    if (w->pointer_down && w->have_pointer) {
        w->drag_dx += (nx - w->pointer_x);
        w->drag_dy += (ny - w->pointer_y);
    }
    w->pointer_x = nx;
    w->pointer_y = ny;
    w->have_pointer = true;
}

static void mw_ptr_button(
    void *data,
    struct wl_pointer *pointer,
    uint32_t serial,
    uint32_t time,
    uint32_t button,
    uint32_t state
) {
    (void)pointer;
    (void)serial;
    (void)time;
    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)data;
    if (button == MW_BTN_LEFT) {
        bool pressed = (state == WL_POINTER_BUTTON_STATE_PRESSED);
        if (pressed && !w->pointer_down) {
            w->clicked = true;
            w->click_x = w->pointer_x;
            w->click_y = w->pointer_y;
        }
        w->pointer_down = pressed;
    }
}

static void mw_ptr_axis(
    void *data,
    struct wl_pointer *pointer,
    uint32_t time,
    uint32_t axis,
    wl_fixed_t value
) {
    (void)data;
    (void)pointer;
    (void)time;
    (void)axis;
    (void)value;
}

static void mw_ptr_frame(void *data, struct wl_pointer *pointer) {
    (void)data;
    (void)pointer;
}

static void mw_ptr_axis_source(void *data, struct wl_pointer *pointer, uint32_t axis_source) {
    (void)data;
    (void)pointer;
    (void)axis_source;
}

static void mw_ptr_axis_stop(
    void *data,
    struct wl_pointer *pointer,
    uint32_t time,
    uint32_t axis
) {
    (void)data;
    (void)pointer;
    (void)time;
    (void)axis;
}

static void mw_ptr_axis_discrete(
    void *data,
    struct wl_pointer *pointer,
    uint32_t axis,
    int32_t discrete
) {
    (void)data;
    (void)pointer;
    (void)axis;
    (void)discrete;
}

static const struct wl_pointer_listener mw_pointer_listener = {
    .enter = mw_ptr_enter,
    .leave = mw_ptr_leave,
    .motion = mw_ptr_motion,
    .button = mw_ptr_button,
    .axis = mw_ptr_axis,
    .frame = mw_ptr_frame,
    .axis_source = mw_ptr_axis_source,
    .axis_stop = mw_ptr_axis_stop,
    .axis_discrete = mw_ptr_axis_discrete,
};

/* Keyboard events (xkbcommon) */

static void mw_kbd_keymap(
    void *data,
    struct wl_keyboard *keyboard,
    uint32_t format,
    int32_t fd,
    uint32_t size
) {
    (void)keyboard;
    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)data;
    if (format != WL_KEYBOARD_KEYMAP_FORMAT_XKB_V1 || size == 0) {
        close(fd);
        return;
    }
    char *map_shm = (char *)mmap(NULL, size, PROT_READ, MAP_PRIVATE, fd, 0);
    close(fd);
    if (map_shm == MAP_FAILED) {
        return;
    }
    if (!w->xkb_ctx) {
        w->xkb_ctx = xkb_context_new(XKB_CONTEXT_NO_FLAGS);
    }
    if (w->xkb_ctx) {
        struct xkb_keymap *km = xkb_keymap_new_from_string(
            w->xkb_ctx, map_shm, XKB_KEYMAP_FORMAT_TEXT_V1, XKB_KEYMAP_COMPILE_NO_FLAGS
        );
        if (km) {
            struct xkb_state *st = xkb_state_new(km);
            if (st) {
                if (w->xkb_state) {
                    xkb_state_unref(w->xkb_state);
                }
                if (w->xkb_keymap) {
                    xkb_keymap_unref(w->xkb_keymap);
                }
                w->xkb_keymap = km;
                w->xkb_state = st;
            } else {
                xkb_keymap_unref(km);
            }
        }
    }
    munmap(map_shm, size);
}

static void mw_kbd_enter(
    void *data,
    struct wl_keyboard *keyboard,
    uint32_t serial,
    struct wl_surface *surface,
    struct wl_array *keys
) {
    (void)data;
    (void)keyboard;
    (void)serial;
    (void)surface;
    (void)keys;
}

static void mw_kbd_leave(
    void *data,
    struct wl_keyboard *keyboard,
    uint32_t serial,
    struct wl_surface *surface
) {
    (void)keyboard;
    (void)serial;
    (void)surface;
    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)data;
    w->key_w = w->key_s = w->key_a = w->key_d = w->key_q = w->key_e = false;
}

static void mw_kbd_key(
    void *data,
    struct wl_keyboard *keyboard,
    uint32_t serial,
    uint32_t time,
    uint32_t key,
    uint32_t state
) {
    (void)keyboard;
    (void)serial;
    (void)time;
    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)data;
    bool pressed = (state == WL_KEYBOARD_KEY_STATE_PRESSED);
    xkb_keysym_t sym = XKB_KEY_NoSymbol;
    if (w->xkb_state) {
        sym = xkb_state_key_get_one_sym(w->xkb_state, key + 8u);
    }

    switch (sym) {
        case XKB_KEY_Escape:
            if (pressed) {
                w->should_close = true;
            }
            break;
        case XKB_KEY_r:
        case XKB_KEY_R:
        case XKB_KEY_F5:
            if (pressed) {
                w->reload_requested = true;
            }
            break;
        case XKB_KEY_w:
        case XKB_KEY_W:
        case XKB_KEY_Up:
            w->key_w = pressed;
            break;
        case XKB_KEY_s:
        case XKB_KEY_S:
        case XKB_KEY_Down:
            w->key_s = pressed;
            break;
        case XKB_KEY_a:
        case XKB_KEY_A:
        case XKB_KEY_Left:
            w->key_a = pressed;
            break;
        case XKB_KEY_d:
        case XKB_KEY_D:
        case XKB_KEY_Right:
            w->key_d = pressed;
            break;
        case XKB_KEY_q:
        case XKB_KEY_Q:
            w->key_q = pressed;
            break;
        case XKB_KEY_e:
        case XKB_KEY_E:
            w->key_e = pressed;
            break;
        default:
            break;
    }
}

static void mw_kbd_modifiers(
    void *data,
    struct wl_keyboard *keyboard,
    uint32_t serial,
    uint32_t mods_depressed,
    uint32_t mods_latched,
    uint32_t mods_locked,
    uint32_t group
) {
    (void)keyboard;
    (void)serial;
    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)data;
    if (w->xkb_state) {
        xkb_state_update_mask(w->xkb_state, mods_depressed, mods_latched, mods_locked, 0, 0, group);
    }
}

static void mw_kbd_repeat_info(
    void *data,
    struct wl_keyboard *keyboard,
    int32_t rate,
    int32_t delay
) {
    (void)data;
    (void)keyboard;
    (void)rate;
    (void)delay;
}

static const struct wl_keyboard_listener mw_keyboard_listener = {
    .keymap = mw_kbd_keymap,
    .enter = mw_kbd_enter,
    .leave = mw_kbd_leave,
    .key = mw_kbd_key,
    .modifiers = mw_kbd_modifiers,
    .repeat_info = mw_kbd_repeat_info,
};

/* Seat & registry listeners */

static void mw_seat_capabilities(void *data, struct wl_seat *seat, uint32_t caps) {
    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)data;
    if ((caps & WL_SEAT_CAPABILITY_POINTER) && !w->pointer) {
        w->pointer = wl_seat_get_pointer(seat);
        wl_pointer_add_listener(w->pointer, &mw_pointer_listener, w);
    }
    if ((caps & WL_SEAT_CAPABILITY_KEYBOARD) && !w->keyboard) {
        w->keyboard = wl_seat_get_keyboard(seat);
        wl_keyboard_add_listener(w->keyboard, &mw_keyboard_listener, w);
    }
}

static void mw_seat_name(void *data, struct wl_seat *seat, const char *name) {
    (void)data;
    (void)seat;
    (void)name;
}

static const struct wl_seat_listener mw_seat_listener = {
    .capabilities = mw_seat_capabilities,
    .name = mw_seat_name,
};

static void mw_registry_global(
    void *data,
    struct wl_registry *registry,
    uint32_t name,
    const char *interface,
    uint32_t version
) {
    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)data;
    if (strcmp(interface, wl_compositor_interface.name) == 0) {
        uint32_t v = version < 4u ? version : 4u;
        w->compositor = (struct wl_compositor *)wl_registry_bind(
            registry, name, &wl_compositor_interface, v
        );
    } else if (strcmp(interface, xdg_wm_base_interface.name) == 0) {
        uint32_t v = version < 2u ? version : 2u;
        w->wm_base = (struct xdg_wm_base *)wl_registry_bind(
            registry, name, &xdg_wm_base_interface, v
        );
        xdg_wm_base_add_listener(w->wm_base, &mw_xdg_wm_base_listener, w);
    } else if (strcmp(interface, wl_seat_interface.name) == 0 && !w->seat) {
        uint32_t v = version < 5u ? version : 5u;
        w->seat = (struct wl_seat *)wl_registry_bind(registry, name, &wl_seat_interface, v);
        wl_seat_add_listener(w->seat, &mw_seat_listener, w);
    }
}

static void mw_registry_remove(void *data, struct wl_registry *registry, uint32_t name) {
    (void)data;
    (void)registry;
    (void)name;
}

static const struct wl_registry_listener mw_registry_listener = {
    .global = mw_registry_global,
    .global_remove = mw_registry_remove,
};

/* ---- wgpu-native swapchain & blit helpers ---- */

static void mw_win_configure_surface(MwWaylandWgpuWindow *w) {
    if (!w->wgpu_surface || !w->device || w->width == 0 || w->height == 0) {
        return;
    }
    WGPUSurfaceConfiguration cfg = WGPU_SURFACE_CONFIGURATION_INIT;
    cfg.device = w->device;
    cfg.format = w->surface_format;
    cfg.usage = WGPUTextureUsage_RenderAttachment;
    cfg.width = w->width;
    cfg.height = w->height;
    cfg.presentMode = WGPUPresentMode_Fifo;
    cfg.alphaMode = WGPUCompositeAlphaMode_Auto;
    wgpuSurfaceConfigure(w->wgpu_surface, &cfg);
    w->needs_reconfigure = false;
}

static bool mw_win_ensure_upload_texture(MwWaylandWgpuWindow *w, uint32_t tex_w, uint32_t tex_h) {
    if (w->upload_tex && w->upload_bg && w->tex_w == tex_w && w->tex_h == tex_h) {
        return true;
    }
    if (w->upload_bg) {
        wgpuBindGroupRelease(w->upload_bg);
        w->upload_bg = NULL;
    }
    if (w->upload_view) {
        wgpuTextureViewRelease(w->upload_view);
        w->upload_view = NULL;
    }
    if (w->upload_tex) {
        wgpuTextureDestroy(w->upload_tex);
        wgpuTextureRelease(w->upload_tex);
        w->upload_tex = NULL;
    }

    WGPUTextureDescriptor tdesc = WGPU_TEXTURE_DESCRIPTOR_INIT;
    tdesc.label = (WGPUStringView){"mw_win_fb_rgba", WGPU_STRLEN};
    tdesc.usage = WGPUTextureUsage_TextureBinding | WGPUTextureUsage_CopyDst;
    tdesc.dimension = WGPUTextureDimension_2D;
    tdesc.size.width = tex_w;
    tdesc.size.height = tex_h;
    tdesc.size.depthOrArrayLayers = 1;
    tdesc.format = WGPUTextureFormat_RGBA8Unorm;
    tdesc.mipLevelCount = 1;
    tdesc.sampleCount = 1;

    w->upload_tex = wgpuDeviceCreateTexture(w->device, &tdesc);
    if (!w->upload_tex) {
        return false;
    }
    w->upload_view = wgpuTextureCreateView(w->upload_tex, NULL);
    if (!w->upload_view) {
        return false;
    }

    WGPUBindGroupEntry entries[2];
    entries[0] = WGPU_BIND_GROUP_ENTRY_INIT;
    entries[0].binding = 0;
    entries[0].textureView = w->upload_view;

    entries[1] = WGPU_BIND_GROUP_ENTRY_INIT;
    entries[1].binding = 1;
    entries[1].sampler = w->sampler;

    WGPUBindGroupDescriptor bg_desc = WGPU_BIND_GROUP_DESCRIPTOR_INIT;
    bg_desc.label = (WGPUStringView){"mw_win_blit_bg0", WGPU_STRLEN};
    bg_desc.layout = w->blit_bgl0;
    bg_desc.entryCount = 2;
    bg_desc.entries = entries;

    w->upload_bg = wgpuDeviceCreateBindGroup(w->device, &bg_desc);
    if (!w->upload_bg) {
        return false;
    }

    w->tex_w = tex_w;
    w->tex_h = tex_h;
    return true;
}

static bool mw_win_init_wgpu(MwWaylandWgpuWindow *w) {
    WGPUInstanceDescriptor idesc = WGPU_INSTANCE_DESCRIPTOR_INIT;
    w->instance = wgpuCreateInstance(&idesc);
    if (!w->instance) {
        return false;
    }

    WGPUSurfaceSourceWaylandSurface wl_src = WGPU_SURFACE_SOURCE_WAYLAND_SURFACE_INIT;
    wl_src.display = w->display;
    wl_src.surface = w->surface;

    WGPUSurfaceDescriptor sdesc = WGPU_SURFACE_DESCRIPTOR_INIT;
    sdesc.nextInChain = &wl_src.chain;
    sdesc.label = (WGPUStringView){"mw_wayland_surface", WGPU_STRLEN};

    w->wgpu_surface = wgpuInstanceCreateSurface(w->instance, &sdesc);
    if (!w->wgpu_surface) {
        return false;
    }

    MwWinAdapterReq areq;
    memset(&areq, 0, sizeof(areq));

    WGPURequestAdapterOptions aopts = WGPU_REQUEST_ADAPTER_OPTIONS_INIT;
    aopts.compatibleSurface = w->wgpu_surface;
    aopts.powerPreference = WGPUPowerPreference_HighPerformance;
    aopts.backendType = WGPUBackendType_Vulkan;

    WGPURequestAdapterCallbackInfo acb = WGPU_REQUEST_ADAPTER_CALLBACK_INFO_INIT;
    acb.mode = WGPUCallbackMode_AllowSpontaneous;
    acb.callback = mw_win_on_adapter;
    acb.userdata1 = &areq;

    (void)wgpuInstanceRequestAdapter(w->instance, &aopts, acb);
    if (!areq.done) {
        wgpuInstanceProcessEvents(w->instance);
    }
    if (!areq.done || areq.status != WGPURequestAdapterStatus_Success || !areq.adapter) {
        memset(&areq, 0, sizeof(areq));
        aopts.backendType = WGPUBackendType_Undefined;
        (void)wgpuInstanceRequestAdapter(w->instance, &aopts, acb);
        if (!areq.done) {
            wgpuInstanceProcessEvents(w->instance);
        }
    }
    if (!areq.done || areq.status != WGPURequestAdapterStatus_Success || !areq.adapter) {
        return false;
    }
    w->adapter = areq.adapter;

    MwWinDeviceReq dreq;
    memset(&dreq, 0, sizeof(dreq));

    WGPUDeviceDescriptor ddesc = WGPU_DEVICE_DESCRIPTOR_INIT;
    ddesc.label = (WGPUStringView){"mw_win_device", WGPU_STRLEN};
    ddesc.defaultQueue.label = (WGPUStringView){"mw_win_queue", WGPU_STRLEN};
    ddesc.uncapturedErrorCallbackInfo.callback = mw_win_on_uncaptured_error;

    WGPURequestDeviceCallbackInfo dcb = WGPU_REQUEST_DEVICE_CALLBACK_INFO_INIT;
    dcb.mode = WGPUCallbackMode_AllowSpontaneous;
    dcb.callback = mw_win_on_device;
    dcb.userdata1 = &dreq;

    (void)wgpuAdapterRequestDevice(w->adapter, &ddesc, dcb);
    if (!dreq.done) {
        wgpuInstanceProcessEvents(w->instance);
    }
    if (!dreq.done || dreq.status != WGPURequestDeviceStatus_Success || !dreq.device) {
        return false;
    }
    w->device = dreq.device;
    w->queue = wgpuDeviceGetQueue(w->device);
    if (!w->queue) {
        return false;
    }

    WGPUSurfaceCapabilities caps = WGPU_SURFACE_CAPABILITIES_INIT;
    w->surface_format = WGPUTextureFormat_BGRA8Unorm;
    if (wgpuSurfaceGetCapabilities(w->wgpu_surface, w->adapter, &caps) == WGPUStatus_Success) {
        if (caps.formatCount > 0 && caps.formats) {
            w->surface_format = caps.formats[0];
            for (size_t i = 0; i < caps.formatCount; i++) {
                if (caps.formats[i] == WGPUTextureFormat_BGRA8Unorm ||
                    caps.formats[i] == WGPUTextureFormat_RGBA8Unorm) {
                    w->surface_format = caps.formats[i];
                    break;
                }
            }
        }
        wgpuSurfaceCapabilitiesFreeMembers(caps);
    }

    WGPUShaderSourceWGSL wgsl_src = WGPU_SHADER_SOURCE_WGSL_INIT;
    wgsl_src.chain.sType = WGPUSType_ShaderSourceWGSL;
    wgsl_src.code.data = MW_WIN_BLIT_WGSL;
    wgsl_src.code.length = sizeof(MW_WIN_BLIT_WGSL) - 1u;

    WGPUShaderModuleDescriptor sm_desc = WGPU_SHADER_MODULE_DESCRIPTOR_INIT;
    sm_desc.nextInChain = &wgsl_src.chain;
    sm_desc.label = (WGPUStringView){"mw_win_blit_shader", WGPU_STRLEN};

    w->blit_shader = wgpuDeviceCreateShaderModule(w->device, &sm_desc);
    if (!w->blit_shader) {
        return false;
    }

    WGPUColorTargetState color_target = WGPU_COLOR_TARGET_STATE_INIT;
    color_target.format = w->surface_format;
    color_target.writeMask = WGPUColorWriteMask_All;

    WGPUFragmentState frag = WGPU_FRAGMENT_STATE_INIT;
    frag.module = w->blit_shader;
    frag.entryPoint = (WGPUStringView){"fs_main", WGPU_STRLEN};
    frag.targetCount = 1;
    frag.targets = &color_target;

    WGPURenderPipelineDescriptor rp_desc = WGPU_RENDER_PIPELINE_DESCRIPTOR_INIT;
    rp_desc.label = (WGPUStringView){"mw_win_blit_pipeline", WGPU_STRLEN};
    rp_desc.vertex.module = w->blit_shader;
    rp_desc.vertex.entryPoint = (WGPUStringView){"vs_main", WGPU_STRLEN};
    rp_desc.primitive.topology = WGPUPrimitiveTopology_TriangleList;
    rp_desc.primitive.frontFace = WGPUFrontFace_CCW;
    rp_desc.primitive.cullMode = WGPUCullMode_None;
    rp_desc.multisample.count = 1;
    rp_desc.multisample.mask = 0xFFFFFFFFu;
    rp_desc.fragment = &frag;

    w->blit_pipeline = wgpuDeviceCreateRenderPipeline(w->device, &rp_desc);
    if (!w->blit_pipeline) {
        return false;
    }
    w->blit_bgl0 = wgpuRenderPipelineGetBindGroupLayout(w->blit_pipeline, 0);
    if (!w->blit_bgl0) {
        return false;
    }

    WGPUSamplerDescriptor smp_desc = WGPU_SAMPLER_DESCRIPTOR_INIT;
    smp_desc.magFilter = WGPUFilterMode_Linear;
    smp_desc.minFilter = WGPUFilterMode_Linear;
    smp_desc.addressModeU = WGPUAddressMode_ClampToEdge;
    smp_desc.addressModeV = WGPUAddressMode_ClampToEdge;
    smp_desc.maxAnisotropy = 1;
    w->sampler = wgpuDeviceCreateSampler(w->device, &smp_desc);
    if (!w->sampler) {
        return false;
    }

    mw_win_configure_surface(w);
    return true;
}

/* ---- Public Window Host C ABI (`mw_win_*`) ---- */

uint64_t mw_win_create(const char *title, uint32_t width, uint32_t height) {
    if (width == 0) {
        width = 1024;
    }
    if (height == 0) {
        height = 720;
    }

    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)calloc(1, sizeof(MwWaylandWgpuWindow));
    if (!w) {
        return 0;
    }
    w->width = width;
    w->height = height;

    w->display = wl_display_connect(NULL);
    if (!w->display) {
        free(w);
        return 0;
    }

    w->registry = wl_display_get_registry(w->display);
    wl_registry_add_listener(w->registry, &mw_registry_listener, w);
    wl_display_roundtrip(w->display);

    if (!w->compositor || !w->wm_base) {
        mw_win_destroy((uint64_t)(uintptr_t)w);
        return 0;
    }

    w->surface = wl_compositor_create_surface(w->compositor);
    if (!w->surface) {
        mw_win_destroy((uint64_t)(uintptr_t)w);
        return 0;
    }

    w->xdg_surface = xdg_wm_base_get_xdg_surface(w->wm_base, w->surface);
    xdg_surface_add_listener(w->xdg_surface, &mw_xdg_surface_listener, w);

    w->xdg_toplevel = xdg_surface_get_toplevel(w->xdg_surface);
    xdg_toplevel_add_listener(w->xdg_toplevel, &mw_xdg_toplevel_listener, w);
    xdg_toplevel_set_title(w->xdg_toplevel, (title && title[0]) ? title : "Malssemblium");
    xdg_toplevel_set_app_id(w->xdg_toplevel, "malssemblium");

    wl_surface_commit(w->surface);
    wl_display_roundtrip(w->display);

    if (!mw_win_init_wgpu(w)) {
        mw_win_destroy((uint64_t)(uintptr_t)w);
        return 0;
    }

    return (uint64_t)(uintptr_t)w;
}

int32_t mw_win_poll_events(uint64_t win, MwWinEvents *out_ev) {
    if (!win || !out_ev) {
        return -1;
    }
    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)((uintptr_t)win);

    while (wl_display_prepare_read(w->display) != 0) {
        if (wl_display_dispatch_pending(w->display) < 0) {
            w->should_close = true;
            break;
        }
    }
    if (wl_display_flush(w->display) < 0 && errno != EAGAIN) {
        wl_display_cancel_read(w->display);
        w->should_close = true;
    } else {
        struct pollfd pfd;
        pfd.fd = wl_display_get_fd(w->display);
        pfd.events = POLLIN;
        pfd.revents = 0;
        if (poll(&pfd, 1, 0) > 0 && (pfd.revents & POLLIN)) {
            if (wl_display_read_events(w->display) < 0) {
                w->should_close = true;
            }
        } else {
            wl_display_cancel_read(w->display);
        }
        if (wl_display_dispatch_pending(w->display) < 0) {
            w->should_close = true;
        }
    }

    memset(out_ev, 0, sizeof(*out_ev));
    out_ev->width = w->width;
    out_ev->height = w->height;
    out_ev->resized = w->resized ? 1u : 0u;
    out_ev->should_close = w->should_close ? 1u : 0u;
    out_ev->reload_requested = w->reload_requested ? 1u : 0u;
    out_ev->pointer_down = w->pointer_down ? 1u : 0u;
    out_ev->pointer_x = w->pointer_x;
    out_ev->pointer_y = w->pointer_y;
    out_ev->drag_dx = w->drag_dx;
    out_ev->drag_dy = w->drag_dy;
    out_ev->move_x = (w->key_d ? 1.0f : 0.0f) - (w->key_a ? 1.0f : 0.0f);
    out_ev->move_z = (w->key_w ? 1.0f : 0.0f) - (w->key_s ? 1.0f : 0.0f);
    out_ev->move_y = (w->key_e ? 1.0f : 0.0f) - (w->key_q ? 1.0f : 0.0f);
    out_ev->clicked = w->clicked ? 1u : 0u;
    out_ev->click_x = w->click_x;
    out_ev->click_y = w->click_y;

    /* Reset edge-triggered fields */
    w->resized = false;
    w->reload_requested = false;
    w->drag_dx = 0.0f;
    w->drag_dy = 0.0f;
    w->clicked = false;

    return 0;
}

int32_t mw_win_present_rgba(
    uint64_t win,
    const uint32_t *rgba,
    uint32_t width,
    uint32_t height
) {
    if (!win || !rgba || width == 0 || height == 0) {
        return -1;
    }
    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)((uintptr_t)win);
    if (!w->wgpu_surface || !w->device || !w->queue) {
        return -2;
    }

    if (w->needs_reconfigure) {
        mw_win_configure_surface(w);
    }
    if (!mw_win_ensure_upload_texture(w, width, height)) {
        return -3;
    }

    /* Upload RGBA8888 framebuffer pixels into GPU texture */
    WGPUTexelCopyTextureInfo dst = WGPU_TEXEL_COPY_TEXTURE_INFO_INIT;
    dst.texture = w->upload_tex;
    dst.mipLevel = 0;
    dst.aspect = WGPUTextureAspect_All;

    WGPUTexelCopyBufferLayout layout = WGPU_TEXEL_COPY_BUFFER_LAYOUT_INIT;
    layout.offset = 0;
    layout.bytesPerRow = width * 4u;
    layout.rowsPerImage = height;

    WGPUExtent3D extent = {width, height, 1u};
    wgpuQueueWriteTexture(
        w->queue, &dst, rgba, (size_t)width * (size_t)height * 4u, &layout, &extent
    );

    WGPUSurfaceTexture stex = WGPU_SURFACE_TEXTURE_INIT;
    wgpuSurfaceGetCurrentTexture(w->wgpu_surface, &stex);
    if (stex.status == WGPUSurfaceGetCurrentTextureStatus_Outdated ||
        stex.status == WGPUSurfaceGetCurrentTextureStatus_Lost) {
        if (stex.texture) {
            wgpuTextureRelease(stex.texture);
        }
        mw_win_configure_surface(w);
        return 0;
    }
    if (stex.status != WGPUSurfaceGetCurrentTextureStatus_SuccessOptimal &&
        stex.status != WGPUSurfaceGetCurrentTextureStatus_SuccessSuboptimal) {
        if (stex.texture) {
            wgpuTextureRelease(stex.texture);
        }
        return -4;
    }

    WGPUTextureView target_view = wgpuTextureCreateView(stex.texture, NULL);
    if (!target_view) {
        wgpuTextureRelease(stex.texture);
        return -5;
    }

    WGPUCommandEncoderDescriptor enc_desc = WGPU_COMMAND_ENCODER_DESCRIPTOR_INIT;
    WGPUCommandEncoder enc = wgpuDeviceCreateCommandEncoder(w->device, &enc_desc);
    if (!enc) {
        wgpuTextureViewRelease(target_view);
        wgpuTextureRelease(stex.texture);
        return -6;
    }

    WGPURenderPassColorAttachment color_att = WGPU_RENDER_PASS_COLOR_ATTACHMENT_INIT;
    color_att.view = target_view;
    color_att.depthSlice = WGPU_DEPTH_SLICE_UNDEFINED;
    color_att.loadOp = WGPULoadOp_Clear;
    color_att.storeOp = WGPUStoreOp_Store;
    color_att.clearValue = (WGPUColor){0.04, 0.06, 0.10, 1.0};

    WGPURenderPassDescriptor rp_desc = WGPU_RENDER_PASS_DESCRIPTOR_INIT;
    rp_desc.colorAttachmentCount = 1;
    rp_desc.colorAttachments = &color_att;

    WGPURenderPassEncoder pass = wgpuCommandEncoderBeginRenderPass(enc, &rp_desc);
    wgpuRenderPassEncoderSetPipeline(pass, w->blit_pipeline);
    wgpuRenderPassEncoderSetBindGroup(pass, 0, w->upload_bg, 0, NULL);
    wgpuRenderPassEncoderDraw(pass, 3, 1, 0, 0);
    wgpuRenderPassEncoderEnd(pass);
    wgpuRenderPassEncoderRelease(pass);

    WGPUCommandBufferDescriptor cb_desc = WGPU_COMMAND_BUFFER_DESCRIPTOR_INIT;
    WGPUCommandBuffer cmd = wgpuCommandEncoderFinish(enc, &cb_desc);
    wgpuCommandEncoderRelease(enc);

    wgpuQueueSubmit(w->queue, 1, &cmd);
    wgpuCommandBufferRelease(cmd);

    (void)wgpuSurfacePresent(w->wgpu_surface);
    wgpuTextureViewRelease(target_view);
    wgpuTextureRelease(stex.texture);

    if (stex.status == WGPUSurfaceGetCurrentTextureStatus_SuccessSuboptimal) {
        w->needs_reconfigure = true;
    }
    return 0;
}

void mw_win_destroy(uint64_t win) {
    if (!win) {
        return;
    }
    MwWaylandWgpuWindow *w = (MwWaylandWgpuWindow *)((uintptr_t)win);

    if (w->upload_bg) { wgpuBindGroupRelease(w->upload_bg); }
    if (w->upload_view) { wgpuTextureViewRelease(w->upload_view); }
    if (w->upload_tex) {
        wgpuTextureDestroy(w->upload_tex);
        wgpuTextureRelease(w->upload_tex);
    }
    if (w->sampler) { wgpuSamplerRelease(w->sampler); }
    if (w->blit_bgl0) { wgpuBindGroupLayoutRelease(w->blit_bgl0); }
    if (w->blit_pipeline) { wgpuRenderPipelineRelease(w->blit_pipeline); }
    if (w->blit_shader) { wgpuShaderModuleRelease(w->blit_shader); }
    if (w->queue) { wgpuQueueRelease(w->queue); }
    if (w->device) { wgpuDeviceRelease(w->device); }
    if (w->adapter) { wgpuAdapterRelease(w->adapter); }
    if (w->wgpu_surface) { wgpuSurfaceRelease(w->wgpu_surface); }
    if (w->instance) { wgpuInstanceRelease(w->instance); }

    if (w->xkb_state) { xkb_state_unref(w->xkb_state); }
    if (w->xkb_keymap) { xkb_keymap_unref(w->xkb_keymap); }
    if (w->xkb_ctx) { xkb_context_unref(w->xkb_ctx); }

    if (w->xdg_toplevel) { xdg_toplevel_destroy(w->xdg_toplevel); }
    if (w->xdg_surface) { xdg_surface_destroy(w->xdg_surface); }
    if (w->surface) { wl_surface_destroy(w->surface); }
    if (w->keyboard) { wl_keyboard_destroy(w->keyboard); }
    if (w->pointer) { wl_pointer_destroy(w->pointer); }
    if (w->seat) { wl_seat_destroy(w->seat); }
    if (w->wm_base) { xdg_wm_base_destroy(w->wm_base); }
    if (w->compositor) { wl_compositor_destroy(w->compositor); }
    if (w->registry) { wl_registry_destroy(w->registry); }
    if (w->display) { wl_display_disconnect(w->display); }

    free(w);
}

/* ---- Public POSIX TCP HTTP/1.1 Fetch Helper (`mw_net_*`) ---- */

int64_t mw_net_http_get(
    const char *host,
    uint32_t port,
    const char *path,
    uint8_t *out_buf,
    uint64_t out_cap
) {
    if (!host || !host[0] || !out_buf || out_cap == 0) {
        return -1;
    }
    if (port == 0 || port > 65535u) {
        port = 80u;
    }
    const char *req_path = (path && path[0]) ? path : "/";

    char port_str[16];
    snprintf(port_str, sizeof(port_str), "%u", port);

    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;

    struct addrinfo *res = NULL;
    if (getaddrinfo(host, port_str, &hints, &res) != 0 || !res) {
        return -2;
    }

    int fd = -1;
    for (struct addrinfo *ai = res; ai != NULL; ai = ai->ai_next) {
        fd = socket(ai->ai_family, ai->ai_socktype, ai->ai_protocol);
        if (fd < 0) {
            continue;
        }
        struct timeval tv;
        tv.tv_sec = 5;
        tv.tv_usec = 0;
        (void)setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
        (void)setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));

        if (connect(fd, ai->ai_addr, ai->ai_addrlen) == 0) {
            break;
        }
        close(fd);
        fd = -1;
    }
    freeaddrinfo(res);

    if (fd < 0) {
        return -3;
    }

    char req[2048];
    int req_len = snprintf(
        req,
        sizeof(req),
        "GET %s HTTP/1.1\r\n"
        "Host: %s:%u\r\n"
        "User-Agent: Malssemblium/0.1 (Blood v0.0.26; Mallow Lean 4)\r\n"
        "Accept: text/html,text/plain,*/*\r\n"
        "Connection: close\r\n"
        "\r\n",
        req_path,
        host,
        port
    );
    if (req_len <= 0 || (size_t)req_len >= sizeof(req)) {
        close(fd);
        return -4;
    }

    size_t sent = 0;
    while (sent < (size_t)req_len) {
        ssize_t n = send(fd, req + sent, (size_t)req_len - sent, 0);
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            close(fd);
            return -5;
        }
        if (n == 0) {
            break;
        }
        sent += (size_t)n;
    }

    uint64_t total = 0;
    while (total < out_cap) {
        ssize_t n = recv(fd, out_buf + total, (size_t)(out_cap - total), 0);
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            close(fd);
            return -6;
        }
        if (n == 0) {
            break;
        }
        total += (uint64_t)n;
    }

    close(fd);
    return (int64_t)total;
}
