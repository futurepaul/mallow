#define _POSIX_C_SOURCE 200809L

#include "mw_webgpu_host.h"

#include <png.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include <webgpu/webgpu.h>
#include <webgpu/wgpu.h>

/* 48-byte, 16-byte-aligned uniform struct matching `Params` in raytracer_webgpu.wgsl */
typedef struct MwRaytracerParams {
    uint32_t width;
    uint32_t height;
    uint32_t tick;
    uint32_t flags;
    float cam_x;
    float cam_y;
    float cam_z;
    float yaw;
    float pitch;
    float fov;
    float _p0;
    float _p1;
} MwRaytracerParams;

_Static_assert(sizeof(MwRaytracerParams) == 48, "MwRaytracerParams must be exactly 48 bytes");

typedef struct MwWgpuHost {
    WGPUInstance instance;
    WGPUAdapter adapter;
    WGPUDevice device;
    WGPUQueue queue;

    /* Persistent reusable GPU buffers for high-FPS dispatches */
    WGPUBuffer params_buf;
    WGPUBuffer storage_buf;
    WGPUBuffer readback_buf;
    uint64_t fb_capacity_bytes;

    /* Cached bind group matching (cached_pipe, storage_buf) */
    WGPUBindGroup cached_bg;
    uint64_t cached_pipe_handle;

    char adapter_name[256];
    char last_error[512];
} MwWgpuHost;

typedef struct MwWgpuComputePipe {
    MwWgpuHost *host;
    WGPUShaderModule shader_module;
    WGPUComputePipeline pipeline;
    WGPUBindGroupLayout bind_group_layout0;
} MwWgpuComputePipe;

/* ---- Internal helpers (all static to guarantee zero symbol collisions) ---- */

static double mw_now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

static void mw_set_error(MwWgpuHost *h, const char *fmt, ...) {
    if (!h) {
        return;
    }
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(h->last_error, sizeof(h->last_error), fmt, ap);
    va_end(ap);
}

static const char *mw_backend_name(WGPUBackendType bt) {
    switch (bt) {
        case WGPUBackendType_Vulkan:   return "Vulkan";
        case WGPUBackendType_Metal:    return "Metal";
        case WGPUBackendType_D3D12:    return "D3D12";
        case WGPUBackendType_D3D11:    return "D3D11";
        case WGPUBackendType_OpenGL:   return "OpenGL";
        case WGPUBackendType_OpenGLES: return "OpenGLES";
        case WGPUBackendType_WebGPU:   return "WebGPU";
        case WGPUBackendType_Null:     return "Null";
        default:                       return "Unknown";
    }
}

static const char *mw_adapter_type_name(WGPUAdapterType at) {
    switch (at) {
        case WGPUAdapterType_DiscreteGPU:   return "DiscreteGPU";
        case WGPUAdapterType_IntegratedGPU: return "IntegratedGPU";
        case WGPUAdapterType_CPU:           return "CPU";
        default:                            return "Unknown";
    }
}

static size_t mw_strview_len(WGPUStringView sv) {
    if (!sv.data) {
        return 0;
    }
    if (sv.length == WGPU_STRLEN) {
        return strlen(sv.data);
    }
    return sv.length;
}

/* ---- WebGPU Async Callbacks ---- */

typedef struct MwAdapterReqState {
    bool done;
    WGPURequestAdapterStatus status;
    WGPUAdapter adapter;
    char message[256];
} MwAdapterReqState;

static void mw_on_request_adapter(
    WGPURequestAdapterStatus status,
    WGPUAdapter adapter,
    WGPUStringView message,
    void *userdata1,
    void *userdata2
) {
    (void)userdata2;
    MwAdapterReqState *st = (MwAdapterReqState *)userdata1;
    st->status = status;
    st->adapter = adapter;
    size_t len = mw_strview_len(message);
    if (len > 0 && message.data) {
        if (len >= sizeof(st->message)) {
            len = sizeof(st->message) - 1;
        }
        memcpy(st->message, message.data, len);
        st->message[len] = '\0';
    }
    st->done = true;
}

typedef struct MwDeviceReqState {
    bool done;
    WGPURequestDeviceStatus status;
    WGPUDevice device;
    char message[256];
} MwDeviceReqState;

static void mw_on_request_device(
    WGPURequestDeviceStatus status,
    WGPUDevice device,
    WGPUStringView message,
    void *userdata1,
    void *userdata2
) {
    (void)userdata2;
    MwDeviceReqState *st = (MwDeviceReqState *)userdata1;
    st->status = status;
    st->device = device;
    size_t len = mw_strview_len(message);
    if (len > 0 && message.data) {
        if (len >= sizeof(st->message)) {
            len = sizeof(st->message) - 1;
        }
        memcpy(st->message, message.data, len);
        st->message[len] = '\0';
    }
    st->done = true;
}

static void mw_on_uncaptured_error(
    WGPUDevice const *device,
    WGPUErrorType type,
    WGPUStringView message,
    void *userdata1,
    void *userdata2
) {
    (void)device;
    (void)userdata2;
    MwWgpuHost *h = (MwWgpuHost *)userdata1;
    size_t len = mw_strview_len(message);
    if (h) {
        mw_set_error(
            h,
            "WebGPU error (%d): %.*s",
            (int)type,
            (int)len,
            (message.data ? message.data : "")
        );
    }
    fprintf(
        stderr,
        "[mw_webgpu_host] WebGPU uncaptured error (%d): %.*s\n",
        (int)type,
        (int)len,
        (message.data ? message.data : "")
    );
}

static void mw_on_device_lost(
    WGPUDevice const *device,
    WGPUDeviceLostReason reason,
    WGPUStringView message,
    void *userdata1,
    void *userdata2
) {
    (void)device;
    (void)userdata2;
    if (reason == WGPUDeviceLostReason_Destroyed) {
        return;
    }
    MwWgpuHost *h = (MwWgpuHost *)userdata1;
    size_t len = mw_strview_len(message);
    if (h) {
        mw_set_error(
            h,
            "WebGPU device lost (%d): %.*s",
            (int)reason,
            (int)len,
            (message.data ? message.data : "")
        );
    }
}

typedef struct MwErrorScopeState {
    bool done;
    WGPUPopErrorScopeStatus status;
    WGPUErrorType type;
    char message[384];
} MwErrorScopeState;

static void mw_on_pop_error_scope(
    WGPUPopErrorScopeStatus status,
    WGPUErrorType type,
    WGPUStringView message,
    void *userdata1,
    void *userdata2
) {
    (void)userdata2;
    MwErrorScopeState *st = (MwErrorScopeState *)userdata1;
    st->status = status;
    st->type = type;
    size_t len = mw_strview_len(message);
    if (len > 0 && message.data) {
        if (len >= sizeof(st->message)) {
            len = sizeof(st->message) - 1;
        }
        memcpy(st->message, message.data, len);
        st->message[len] = '\0';
    }
    st->done = true;
}

typedef struct MwMapState {
    bool done;
    WGPUMapAsyncStatus status;
    char message[256];
} MwMapState;

static void mw_on_buffer_map(
    WGPUMapAsyncStatus status,
    WGPUStringView message,
    void *userdata1,
    void *userdata2
) {
    (void)userdata2;
    MwMapState *st = (MwMapState *)userdata1;
    st->status = status;
    size_t len = mw_strview_len(message);
    if (len > 0 && message.data) {
        if (len >= sizeof(st->message)) {
            len = sizeof(st->message) - 1;
        }
        memcpy(st->message, message.data, len);
        st->message[len] = '\0';
    }
    st->done = true;
}

static bool mw_pop_validation_error(MwWgpuHost *h) {
    MwErrorScopeState st;
    memset(&st, 0, sizeof(st));

    WGPUPopErrorScopeCallbackInfo cb = WGPU_POP_ERROR_SCOPE_CALLBACK_INFO_INIT;
    cb.mode = WGPUCallbackMode_AllowSpontaneous;
    cb.callback = mw_on_pop_error_scope;
    cb.userdata1 = &st;

    (void)wgpuDevicePopErrorScope(h->device, cb);
    if (!st.done) {
        wgpuDevicePoll(h->device, WGPU_TRUE, NULL);
    }
    if (!st.done) {
        wgpuInstanceProcessEvents(h->instance);
    }

    if (st.done && st.status == WGPUPopErrorScopeStatus_Success && st.type != WGPUErrorType_NoError) {
        mw_set_error(h, "WebGPU validation error: %s", st.message[0] ? st.message : "unknown");
        return true;
    }
    return false;
}

static bool mw_ensure_fb_buffers(MwWgpuHost *h, uint64_t needed_bytes) {
    if (h->storage_buf && h->readback_buf && h->fb_capacity_bytes >= needed_bytes) {
        return true;
    }

    if (h->cached_bg) {
        wgpuBindGroupRelease(h->cached_bg);
        h->cached_bg = NULL;
        h->cached_pipe_handle = 0;
    }
    if (h->storage_buf) {
        wgpuBufferDestroy(h->storage_buf);
        wgpuBufferRelease(h->storage_buf);
        h->storage_buf = NULL;
    }
    if (h->readback_buf) {
        wgpuBufferDestroy(h->readback_buf);
        wgpuBufferRelease(h->readback_buf);
        h->readback_buf = NULL;
    }
    h->fb_capacity_bytes = 0;

    /* Align capacity up to 256 bytes */
    uint64_t alloc_bytes = (needed_bytes + 255ULL) & ~255ULL;

    WGPUBufferDescriptor sdesc = WGPU_BUFFER_DESCRIPTOR_INIT;
    sdesc.label = (WGPUStringView){"mw_raytracer_fb_storage", WGPU_STRLEN};
    sdesc.usage = WGPUBufferUsage_Storage | WGPUBufferUsage_CopySrc;
    sdesc.size = alloc_bytes;
    sdesc.mappedAtCreation = WGPU_FALSE;

    h->storage_buf = wgpuDeviceCreateBuffer(h->device, &sdesc);
    if (!h->storage_buf) {
        mw_set_error(h, "wgpuDeviceCreateBuffer(storage) failed for %llu bytes", (unsigned long long)alloc_bytes);
        return false;
    }

    WGPUBufferDescriptor rdesc = WGPU_BUFFER_DESCRIPTOR_INIT;
    rdesc.label = (WGPUStringView){"mw_raytracer_fb_readback", WGPU_STRLEN};
    rdesc.usage = WGPUBufferUsage_CopyDst | WGPUBufferUsage_MapRead;
    rdesc.size = alloc_bytes;
    rdesc.mappedAtCreation = WGPU_FALSE;

    h->readback_buf = wgpuDeviceCreateBuffer(h->device, &rdesc);
    if (!h->readback_buf) {
        wgpuBufferDestroy(h->storage_buf);
        wgpuBufferRelease(h->storage_buf);
        h->storage_buf = NULL;
        mw_set_error(h, "wgpuDeviceCreateBuffer(readback) failed for %llu bytes", (unsigned long long)alloc_bytes);
        return false;
    }

    h->fb_capacity_bytes = alloc_bytes;
    return true;
}

static bool mw_ensure_bind_group(MwWgpuHost *h, MwWgpuComputePipe *p, uint64_t pipe_handle) {
    if (h->cached_bg && h->cached_pipe_handle == pipe_handle) {
        return true;
    }
    if (h->cached_bg) {
        wgpuBindGroupRelease(h->cached_bg);
        h->cached_bg = NULL;
        h->cached_pipe_handle = 0;
    }

    WGPUBindGroupEntry entries[2];
    entries[0] = WGPU_BIND_GROUP_ENTRY_INIT;
    entries[0].binding = 0;
    entries[0].buffer = h->params_buf;
    entries[0].offset = 0;
    entries[0].size = sizeof(MwRaytracerParams);

    entries[1] = WGPU_BIND_GROUP_ENTRY_INIT;
    entries[1].binding = 1;
    entries[1].buffer = h->storage_buf;
    entries[1].offset = 0;
    entries[1].size = h->fb_capacity_bytes;

    WGPUBindGroupDescriptor bg_desc = WGPU_BIND_GROUP_DESCRIPTOR_INIT;
    bg_desc.label = (WGPUStringView){"mw_raytracer_bg0", WGPU_STRLEN};
    bg_desc.layout = p->bind_group_layout0;
    bg_desc.entryCount = 2;
    bg_desc.entries = entries;

    h->cached_bg = wgpuDeviceCreateBindGroup(h->device, &bg_desc);
    if (!h->cached_bg) {
        mw_set_error(h, "wgpuDeviceCreateBindGroup failed");
        return false;
    }
    h->cached_pipe_handle = pipe_handle;
    return true;
}

/* ---- Public C ABI ---- */

uint64_t mw_wgpu_host_create(void) {
    MwWgpuHost *h = (MwWgpuHost *)calloc(1, sizeof(MwWgpuHost));
    if (!h) {
        return 0;
    }

    WGPUInstanceDescriptor inst_desc = WGPU_INSTANCE_DESCRIPTOR_INIT;
    h->instance = wgpuCreateInstance(&inst_desc);
    if (!h->instance) {
        free(h);
        return 0;
    }

    /* Request high-performance Vulkan adapter first, falling back to any backend */
    MwAdapterReqState ad_st;
    memset(&ad_st, 0, sizeof(ad_st));

    WGPURequestAdapterOptions ad_opts = WGPU_REQUEST_ADAPTER_OPTIONS_INIT;
    ad_opts.featureLevel = WGPUFeatureLevel_Core;
    ad_opts.powerPreference = WGPUPowerPreference_HighPerformance;
    ad_opts.backendType = WGPUBackendType_Vulkan;
    ad_opts.forceFallbackAdapter = WGPU_FALSE;

    WGPURequestAdapterCallbackInfo ad_cb = WGPU_REQUEST_ADAPTER_CALLBACK_INFO_INIT;
    ad_cb.mode = WGPUCallbackMode_AllowSpontaneous;
    ad_cb.callback = mw_on_request_adapter;
    ad_cb.userdata1 = &ad_st;

    (void)wgpuInstanceRequestAdapter(h->instance, &ad_opts, ad_cb);
    if (!ad_st.done) {
        wgpuInstanceProcessEvents(h->instance);
    }

    if (!ad_st.done || ad_st.status != WGPURequestAdapterStatus_Success || !ad_st.adapter) {
        memset(&ad_st, 0, sizeof(ad_st));
        ad_opts.backendType = WGPUBackendType_Undefined;
        (void)wgpuInstanceRequestAdapter(h->instance, &ad_opts, ad_cb);
        if (!ad_st.done) {
            wgpuInstanceProcessEvents(h->instance);
        }
    }

    if (!ad_st.done || ad_st.status != WGPURequestAdapterStatus_Success || !ad_st.adapter) {
        fprintf(stderr, "[mw_webgpu_host] Failed to acquire WebGPU adapter: %s\n", ad_st.message);
        wgpuInstanceRelease(h->instance);
        free(h);
        return 0;
    }
    h->adapter = ad_st.adapter;

    /* Query adapter info for human-readable name */
    WGPUAdapterInfo info = WGPU_ADAPTER_INFO_INIT;
    if (wgpuAdapterGetInfo(h->adapter, &info) == WGPUStatus_Success) {
        size_t dev_len = mw_strview_len(info.device);
        size_t desc_len = mw_strview_len(info.description);
        if (dev_len > 0 && info.device.data) {
            snprintf(
                h->adapter_name,
                sizeof(h->adapter_name),
                "%.*s (%s, %s)",
                (int)dev_len,
                info.device.data,
                mw_backend_name(info.backendType),
                mw_adapter_type_name(info.adapterType)
            );
        } else if (desc_len > 0 && info.description.data) {
            snprintf(
                h->adapter_name,
                sizeof(h->adapter_name),
                "%.*s (%s, %s)",
                (int)desc_len,
                info.description.data,
                mw_backend_name(info.backendType),
                mw_adapter_type_name(info.adapterType)
            );
        } else {
            snprintf(
                h->adapter_name,
                sizeof(h->adapter_name),
                "WebGPU Adapter (%s, %s)",
                mw_backend_name(info.backendType),
                mw_adapter_type_name(info.adapterType)
            );
        }
        wgpuAdapterInfoFreeMembers(info);
    } else {
        snprintf(h->adapter_name, sizeof(h->adapter_name), "Unknown WebGPU Adapter");
    }

    /* Request device */
    MwDeviceReqState dev_st;
    memset(&dev_st, 0, sizeof(dev_st));

    WGPUDeviceDescriptor dev_desc = WGPU_DEVICE_DESCRIPTOR_INIT;
    dev_desc.label = (WGPUStringView){"mw_webgpu_host_device", WGPU_STRLEN};
    dev_desc.defaultQueue.label = (WGPUStringView){"mw_webgpu_host_queue", WGPU_STRLEN};
    dev_desc.deviceLostCallbackInfo.mode = WGPUCallbackMode_AllowSpontaneous;
    dev_desc.deviceLostCallbackInfo.callback = mw_on_device_lost;
    dev_desc.deviceLostCallbackInfo.userdata1 = h;
    dev_desc.uncapturedErrorCallbackInfo.callback = mw_on_uncaptured_error;
    dev_desc.uncapturedErrorCallbackInfo.userdata1 = h;

    WGPURequestDeviceCallbackInfo dev_cb = WGPU_REQUEST_DEVICE_CALLBACK_INFO_INIT;
    dev_cb.mode = WGPUCallbackMode_AllowSpontaneous;
    dev_cb.callback = mw_on_request_device;
    dev_cb.userdata1 = &dev_st;

    (void)wgpuAdapterRequestDevice(h->adapter, &dev_desc, dev_cb);
    if (!dev_st.done) {
        wgpuInstanceProcessEvents(h->instance);
    }

    if (!dev_st.done || dev_st.status != WGPURequestDeviceStatus_Success || !dev_st.device) {
        fprintf(stderr, "[mw_webgpu_host] Failed to acquire WebGPU device: %s\n", dev_st.message);
        wgpuAdapterRelease(h->adapter);
        wgpuInstanceRelease(h->instance);
        free(h);
        return 0;
    }

    h->device = dev_st.device;
    h->queue = wgpuDeviceGetQueue(h->device);
    if (!h->queue) {
        wgpuDeviceRelease(h->device);
        wgpuAdapterRelease(h->adapter);
        wgpuInstanceRelease(h->instance);
        free(h);
        return 0;
    }

    /* Allocate persistent 48-byte Params uniform buffer */
    WGPUBufferDescriptor pdesc = WGPU_BUFFER_DESCRIPTOR_INIT;
    pdesc.label = (WGPUStringView){"mw_raytracer_params", WGPU_STRLEN};
    pdesc.usage = WGPUBufferUsage_Uniform | WGPUBufferUsage_CopyDst;
    pdesc.size = sizeof(MwRaytracerParams);
    pdesc.mappedAtCreation = WGPU_FALSE;

    h->params_buf = wgpuDeviceCreateBuffer(h->device, &pdesc);
    if (!h->params_buf) {
        wgpuQueueRelease(h->queue);
        wgpuDeviceRelease(h->device);
        wgpuAdapterRelease(h->adapter);
        wgpuInstanceRelease(h->instance);
        free(h);
        return 0;
    }

    return (uint64_t)(uintptr_t)h;
}

uint64_t mw_wgpu_host_adapter_name(uint64_t host, uint8_t *out_buf, uint64_t out_cap) {
    if (!host) {
        return 0;
    }
    const MwWgpuHost *h = (const MwWgpuHost *)(uintptr_t)host;
    size_t len = strlen(h->adapter_name);
    if (!out_buf || out_cap == 0) {
        return (uint64_t)len;
    }
    size_t copy_len = len;
    if (copy_len >= (size_t)out_cap) {
        copy_len = (size_t)out_cap - 1;
    }
    if (copy_len > 0) {
        memcpy(out_buf, h->adapter_name, copy_len);
    }
    out_buf[copy_len] = '\0';
    return (uint64_t)copy_len;
}

const char *mw_wgpu_host_adapter_cstr(uint64_t host) {
    if (!host) {
        return "";
    }
    const MwWgpuHost *h = (const MwWgpuHost *)(uintptr_t)host;
    return h->adapter_name;
}

const char *mw_wgpu_host_last_error(uint64_t host) {
    if (!host) {
        return "";
    }
    const MwWgpuHost *h = (const MwWgpuHost *)(uintptr_t)host;
    return h->last_error;
}

uint64_t mw_wgpu_host_compile_compute(
    uint64_t host,
    const uint8_t *wgsl_ptr,
    uint64_t wgsl_len,
    const uint8_t *entry_ptr,
    uint64_t entry_len
) {
    if (!host || !wgsl_ptr || wgsl_len == 0) {
        return 0;
    }
    MwWgpuHost *h = (MwWgpuHost *)(uintptr_t)host;
    h->last_error[0] = '\0';

    const char *entry_name = "main";
    size_t entry_name_len = 4;
    if (entry_ptr && entry_len > 0) {
        entry_name = (const char *)entry_ptr;
        entry_name_len = (size_t)entry_len;
    }

    wgpuDevicePushErrorScope(h->device, WGPUErrorFilter_Validation);

    WGPUShaderSourceWGSL wgsl_src = WGPU_SHADER_SOURCE_WGSL_INIT;
    wgsl_src.chain.next = NULL;
    wgsl_src.chain.sType = WGPUSType_ShaderSourceWGSL;
    wgsl_src.code.data = (const char *)wgsl_ptr;
    wgsl_src.code.length = (size_t)wgsl_len;

    WGPUShaderModuleDescriptor sm_desc = WGPU_SHADER_MODULE_DESCRIPTOR_INIT;
    sm_desc.nextInChain = &wgsl_src.chain;
    sm_desc.label = (WGPUStringView){"mw_compute_wgsl_module", WGPU_STRLEN};

    WGPUShaderModule mod = wgpuDeviceCreateShaderModule(h->device, &sm_desc);
    bool sm_err = mw_pop_validation_error(h);
    if (!mod || sm_err) {
        if (mod) {
            wgpuShaderModuleRelease(mod);
        }
        if (!h->last_error[0]) {
            mw_set_error(h, "wgpuDeviceCreateShaderModule failed");
        }
        return 0;
    }

    wgpuDevicePushErrorScope(h->device, WGPUErrorFilter_Validation);

    WGPUComputePipelineDescriptor cp_desc = WGPU_COMPUTE_PIPELINE_DESCRIPTOR_INIT;
    cp_desc.label = (WGPUStringView){"mw_compute_pipeline", WGPU_STRLEN};
    cp_desc.layout = NULL; /* Auto-derived layout supports arbitrary WGSL shaders */
    cp_desc.compute.module = mod;
    cp_desc.compute.entryPoint.data = entry_name;
    cp_desc.compute.entryPoint.length = entry_name_len;

    WGPUComputePipeline pipeline = wgpuDeviceCreateComputePipeline(h->device, &cp_desc);
    bool cp_err = mw_pop_validation_error(h);
    if (!pipeline || cp_err) {
        if (pipeline) {
            wgpuComputePipelineRelease(pipeline);
        }
        wgpuShaderModuleRelease(mod);
        if (!h->last_error[0]) {
            mw_set_error(h, "wgpuDeviceCreateComputePipeline failed");
        }
        return 0;
    }

    WGPUBindGroupLayout bgl0 = wgpuComputePipelineGetBindGroupLayout(pipeline, 0);
    if (!bgl0) {
        wgpuComputePipelineRelease(pipeline);
        wgpuShaderModuleRelease(mod);
        mw_set_error(h, "wgpuComputePipelineGetBindGroupLayout(0) failed");
        return 0;
    }

    MwWgpuComputePipe *p = (MwWgpuComputePipe *)calloc(1, sizeof(MwWgpuComputePipe));
    if (!p) {
        wgpuBindGroupLayoutRelease(bgl0);
        wgpuComputePipelineRelease(pipeline);
        wgpuShaderModuleRelease(mod);
        mw_set_error(h, "Out of memory allocating pipeline wrapper");
        return 0;
    }

    p->host = h;
    p->shader_module = mod;
    p->pipeline = pipeline;
    p->bind_group_layout0 = bgl0;

    return (uint64_t)(uintptr_t)p;
}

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
) {
    if (!host || !pipe || !out_rgba || width == 0 || height == 0) {
        return -1;
    }

    uint64_t total_pixels = (uint64_t)width * (uint64_t)height;
    if (out_pixels < total_pixels) {
        return -2;
    }

    MwWgpuHost *h = (MwWgpuHost *)(uintptr_t)host;
    MwWgpuComputePipe *p = (MwWgpuComputePipe *)(uintptr_t)pipe;
    if (p->host != h) {
        mw_set_error(h, "Pipeline does not belong to this WebGPU host");
        return -3;
    }

    uint64_t byte_size = total_pixels * sizeof(uint32_t);
    if (!mw_ensure_fb_buffers(h, byte_size)) {
        return -4;
    }
    if (!mw_ensure_bind_group(h, p, pipe)) {
        return -5;
    }

    MwRaytracerParams params;
    memset(&params, 0, sizeof(params));
    params.width = width;
    params.height = height;
    params.tick = tick;
    params.flags = 0u;
    params.cam_x = cam_x;
    params.cam_y = cam_y;
    params.cam_z = cam_z;
    params.yaw = yaw;
    params.pitch = pitch;
    params.fov = 55.0f;

    double t0 = mw_now_ms();

    wgpuQueueWriteBuffer(h->queue, h->params_buf, 0, &params, sizeof(params));

    WGPUCommandEncoderDescriptor enc_desc = WGPU_COMMAND_ENCODER_DESCRIPTOR_INIT;
    enc_desc.label = (WGPUStringView){"mw_raytracer_encoder", WGPU_STRLEN};
    WGPUCommandEncoder encoder = wgpuDeviceCreateCommandEncoder(h->device, &enc_desc);
    if (!encoder) {
        mw_set_error(h, "wgpuDeviceCreateCommandEncoder failed");
        return -6;
    }

    WGPUComputePassDescriptor pass_desc = WGPU_COMPUTE_PASS_DESCRIPTOR_INIT;
    pass_desc.label = (WGPUStringView){"mw_raytracer_compute_pass", WGPU_STRLEN};
    WGPUComputePassEncoder pass = wgpuCommandEncoderBeginComputePass(encoder, &pass_desc);
    wgpuComputePassEncoderSetPipeline(pass, p->pipeline);
    wgpuComputePassEncoderSetBindGroup(pass, 0, h->cached_bg, 0, NULL);

    uint32_t wg_x = (width + 15u) / 16u;
    uint32_t wg_y = (height + 15u) / 16u;
    wgpuComputePassEncoderDispatchWorkgroups(pass, wg_x, wg_y, 1u);
    wgpuComputePassEncoderEnd(pass);
    wgpuComputePassEncoderRelease(pass);

    wgpuCommandEncoderCopyBufferToBuffer(encoder, h->storage_buf, 0, h->readback_buf, 0, byte_size);

    WGPUCommandBufferDescriptor cb_desc = WGPU_COMMAND_BUFFER_DESCRIPTOR_INIT;
    cb_desc.label = (WGPUStringView){"mw_raytracer_cmd_buf", WGPU_STRLEN};
    WGPUCommandBuffer cmd = wgpuCommandEncoderFinish(encoder, &cb_desc);
    wgpuCommandEncoderRelease(encoder);
    if (!cmd) {
        mw_set_error(h, "wgpuCommandEncoderFinish failed");
        return -7;
    }

    WGPUSubmissionIndex sub_idx = wgpuQueueSubmitForIndex(h->queue, 1, &cmd);
    wgpuCommandBufferRelease(cmd);

    MwMapState map_st;
    memset(&map_st, 0, sizeof(map_st));

    WGPUBufferMapCallbackInfo map_cb = WGPU_BUFFER_MAP_CALLBACK_INFO_INIT;
    map_cb.mode = WGPUCallbackMode_AllowSpontaneous;
    map_cb.callback = mw_on_buffer_map;
    map_cb.userdata1 = &map_st;

    (void)wgpuBufferMapAsync(h->readback_buf, WGPUMapMode_Read, 0, (size_t)byte_size, map_cb);

    while (!map_st.done) {
        wgpuDevicePoll(h->device, WGPU_TRUE, &sub_idx);
    }

    if (map_st.status != WGPUMapAsyncStatus_Success) {
        mw_set_error(h, "wgpuBufferMapAsync failed (%d): %s", (int)map_st.status, map_st.message);
        return -8;
    }

    const void *mapped = wgpuBufferGetConstMappedRange(h->readback_buf, 0, (size_t)byte_size);
    if (!mapped) {
        wgpuBufferUnmap(h->readback_buf);
        mw_set_error(h, "wgpuBufferGetConstMappedRange returned NULL");
        return -9;
    }

    memcpy(out_rgba, mapped, (size_t)byte_size);
    wgpuBufferUnmap(h->readback_buf);

    double elapsed_ms = mw_now_ms() - t0;
    if (out_gpu_ms) {
        *out_gpu_ms = elapsed_ms;
    }

    return 0;
}

int32_t mw_wgpu_host_save_png(
    const char *path,
    const uint32_t *rgba,
    uint32_t width,
    uint32_t height
) {
    if (!path || !rgba || width == 0 || height == 0) {
        return -1;
    }

    FILE *fp = fopen(path, "wb");
    if (!fp) {
        return -2;
    }

    png_structp png_ptr = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
    if (!png_ptr) {
        fclose(fp);
        return -3;
    }

    png_infop info_ptr = png_create_info_struct(png_ptr);
    if (!info_ptr) {
        png_destroy_write_struct(&png_ptr, NULL);
        fclose(fp);
        return -4;
    }

    if (setjmp(png_jmpbuf(png_ptr))) {
        png_destroy_write_struct(&png_ptr, &info_ptr);
        fclose(fp);
        return -5;
    }

    png_init_io(png_ptr, fp);
    png_set_IHDR(
        png_ptr,
        info_ptr,
        width,
        height,
        8,
        PNG_COLOR_TYPE_RGBA,
        PNG_INTERLACE_NONE,
        PNG_COMPRESSION_TYPE_DEFAULT,
        PNG_FILTER_TYPE_DEFAULT
    );
    png_write_info(png_ptr, info_ptr);

    const uint8_t *base = (const uint8_t *)rgba;
    size_t row_bytes = (size_t)width * 4u;
    for (uint32_t y = 0; y < height; y++) {
        png_bytep row = (png_bytep)(base + (size_t)y * row_bytes);
        png_write_row(png_ptr, row);
    }

    png_write_end(png_ptr, NULL);
    png_destroy_write_struct(&png_ptr, &info_ptr);
    fclose(fp);
    return 0;
}

void mw_wgpu_host_destroy_pipeline(uint64_t pipe) {
    if (!pipe) {
        return;
    }
    MwWgpuComputePipe *p = (MwWgpuComputePipe *)(uintptr_t)pipe;
    if (p->host && p->host->cached_pipe_handle == pipe) {
        if (p->host->cached_bg) {
            wgpuBindGroupRelease(p->host->cached_bg);
            p->host->cached_bg = NULL;
        }
        p->host->cached_pipe_handle = 0;
    }
    if (p->bind_group_layout0) {
        wgpuBindGroupLayoutRelease(p->bind_group_layout0);
    }
    if (p->pipeline) {
        wgpuComputePipelineRelease(p->pipeline);
    }
    if (p->shader_module) {
        wgpuShaderModuleRelease(p->shader_module);
    }
    free(p);
}

void mw_wgpu_host_destroy(uint64_t host) {
    if (!host) {
        return;
    }
    MwWgpuHost *h = (MwWgpuHost *)(uintptr_t)host;
    if (h->cached_bg) {
        wgpuBindGroupRelease(h->cached_bg);
    }
    if (h->readback_buf) {
        wgpuBufferDestroy(h->readback_buf);
        wgpuBufferRelease(h->readback_buf);
    }
    if (h->storage_buf) {
        wgpuBufferDestroy(h->storage_buf);
        wgpuBufferRelease(h->storage_buf);
    }
    if (h->params_buf) {
        wgpuBufferDestroy(h->params_buf);
        wgpuBufferRelease(h->params_buf);
    }
    if (h->queue) {
        wgpuQueueRelease(h->queue);
    }
    if (h->device) {
        wgpuDeviceDestroy(h->device);
        wgpuDeviceRelease(h->device);
    }
    if (h->adapter) {
        wgpuAdapterRelease(h->adapter);
    }
    if (h->instance) {
        wgpuInstanceRelease(h->instance);
    }
    free(h);
}
