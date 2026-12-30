# Malssemblium — Mallow + Blood UI Desktop Browser

A native Linux desktop browser written in **Blood `v0.0.26`** on a Wayland + `wgpu-native v29.0.1.1` UI stack, backed by **Lean-4-certified Mallow (`.mlw`) x86-64 (+AVX2/+BMI2) browser engine kernels** compiled directly to verified ELF64 object files (`--deny-unsafe --emit elf`), linked via `mallow bindgen --blood`, and hosting a live **WebGPU `@compute` 3D raytracer** on Vulkan GPUs (>9,000 FPS on an NVIDIA GeForce RTX 5070 Ti).

## Architecture

| Layer | Implementation | Verification | Role |
|---|---|---|---|
| **HTML DOM Parser** | `kernels/dom_html.mlw` | 15 procs, **63/63** bounds elided, 0 unsafe, 0 assumptions, Lean certified | Flat 64-byte `DomNode` pool (`html_parse_dom`, `html_find_first_tag`) |
| **CSS Cascade Engine** | `kernels/dom_css.mlw` | 21 procs, **90/90** bounds elided, 0 unsafe, 0 assumptions, Lean certified | `<style>` parser & cascade (`css_parse_stylesheet`, `css_compute_styles`) |
| **Box Layout Engine** | `kernels/render_layout.mlw` | 2 procs, **61/61** bounds elided, 0 unsafe, 0 assumptions, Lean certified | Stackless box layout & hit testing (`layout_compute_tree`, `layout_hit_test`) |
| **AVX2 Compositor & Font** | `kernels/render_fb.mlw` | 6 procs, **16/16** bounds elided, 0 unsafe, 0 assumptions, Lean certified | AVX2 clear/rect/blit & 8x8 bitmap font (`fb_fill_u32_avx2`, `fb_fill_rect`, `fb_draw_border`, `fb_blit_rgba`, `fb_draw_text`) |
| **HTTP/1.1 Parser** | `kernels/net_http.mlw` | 29 procs, **140/140** bounds elided, 2 LRAT laws, 0 unsafe, 0 assumptions, Lean certified | Wire HTTP/1.1 parser & unchunker (`http_find_header_end`, `http_parse_status_line`, `http_parse_headers`, `http_unchunk`) |
| **Native WebGPU Host** | `csrc/mw_webgpu_host.{h,c}` | C11 `-Wall -Wextra -Werror` | Compiles page WGSL `@compute` shaders and dispatches live raytracer frames via `wgpu-native` + `libpng16` |
| **Wayland + wgpu Window** | `csrc/mw_wayland_wgpu_window.{h,c}` | C11 `-Wall -Wextra -Werror` | Native Wayland `xdg_toplevel` surface, Vulkan RGBA8888 swapchain, input handling, POSIX TCP `mw_net_http_get` |
| **Browser Shell** | `src/main.blood` + `package.blood` | `blood check` + `blood lint` (0 findings) | CLI, file/HTTP loading, Mallow FFI services, WebGPU compute loop, AVX2 compositing, Wayland/headless output |
| **Hosted WebGPU App** | `assets/raytracer_webgpu.{html,wgsl}` | Verified end-to-end | 3D reflective sphere & checkerboard raytracer in WGSL `@compute` |

**Total across all 5 Mallow kernels:** 73 safe procedures, **370/370 bounds elided (100%)** (230/230 across the 4 core DOM/CSS/layout/framebuffer kernels + 140/140 in `net_http.mlw`), 0 unsafe, 0 trust boundaries, direct hermetic ELF64 emission (`PATH="" MALLOW_CERT_BIN=/bin/false mallow build --deny-unsafe --emit elf`).

## Quick Start & End-to-End Verification

```bash
./build.sh
```

`build.sh` runs the full pipeline cleanly:
1. Checks canonical formatting (`mallow fmt --check`), runs in-process Lean 4 certification (`mallow check --deny-unsafe --certify-inproc --assumptions`), emits Lean-verified ELF64 `.o` files hermetically (`PATH="" MALLOW_CERT_BIN=/bin/false mallow build --deny-unsafe --emit elf`), regenerates Blood FFI bindings (`src/mw_*.blood`), and archives `vendor/lib/libmalssemblium_kernels.a`.
2. Generates `xdg-shell` Wayland bindings and compiles `csrc/mw_webgpu_host.c` + `csrc/mw_wayland_wgpu_window.c` with `-Wall -Wextra -Werror` into `vendor/lib/libmw_browser_host.a` (and copies `libwgpu_native.a` as a regular file into `vendor/lib/`).
3. Runs `BLOOD_JOBS=2 blood check`, `blood lint`, and `blood build --release malssemblium.main -o .build/malssemblium`.
4. Runs headless end-to-end verification against both `assets/raytracer_webgpu.html` (`--file`) and a live loopback HTTP/1.1 server (`--url`), auditing DOM/CSS/Layout/HTTP/WebGPU telemetry and rendered PNG color diversity.

## Running Malssemblium

```bash
# Interactive Wayland desktop window (local file)
./.build/malssemblium --file assets/raytracer_webgpu.html

# Interactive Wayland desktop window (live HTTP/1.1 server)
./.build/malssemblium --url http://127.0.0.1:8080/raytracer_webgpu.html

# Headless screenshot + telemetry
./.build/malssemblium \
    --headless \
    --file assets/raytracer_webgpu.html \
    --screenshot /tmp/malssemblium.png \
    --width 1024 --height 720 --frames 15
```

### Interactive Controls
- **Left-click + drag:** Orbit camera (yaw / pitch)
- **W / A / S / D** or **Arrow keys:** Move camera horizontally / forward-back
- **Q / E:** Move camera down / up
- **R / F5:** Reset camera
- **Esc** or window close button: Exit
