# Deterministic 7-Target IEEE-754 `f32` Physics + Reflective Ray Tracer

A 100% real, `--deny-unsafe` Mallow showcase that simulates **5 glossy elastic spheres** undergoing 3D rigid-body collisions and renders a **1-bounce mirror-reflective 3D ray tracer** (`640×360` RGBA8, hard shadows, Blinn-Phong specular highlights, checkerboard arena floor, horizon sky gradient) with **0 differing bits across all 7 Mallow compilation targets on real hardware**:

1. **x86-64 ELF64** (`--target x86_64 --emit elf --require-tv-all`)
2. **ARM64 Mach-O** (`--target arm64 --emit macho --require-tv-all`)
3. **WebAssembly (Wasm32)** (`--target wasm32 --emit wasm --require-tv-all`)
4. **NVIDIA PTX** (`--target ptx --emit ptx --require-tv-all --require-ptx-race-static`)
5. **Vulkan SPIR-V** (`--target ptx --emit spv`, validated by `spirv-val --target-env vulkan1.4`)
6. **Apple Metal** (`--target ptx --emit metal`, compiled with `-fno-fast-math -ffp-contract=off`)
7. **WebGPU WGSL** (`--target ptx --emit wgsl`, validated & translated by `naga` -> Vulkan SPIR-V)

## Architecture

Every kernel compiles with `--deny-unsafe` and zero trust-escaping tricks:

| File | Role | Targets |
| --- | --- | --- |
| `common.mlw` | `Sphere` & `RayHit` 16-byte aligned layouts, algebraic FMA fence `fmul`, division-free IEEE-754 `frcp_*` & `frsqrt_*` | Imported by all kernels |
| `physics_cpu.mlw` | 4-substep/frame symplectic Euler + floor/wall bounces + 3D elastic sphere-sphere collisions | `x86_64`, `arm64`, `wasm32` |
| `physics_gpu.mlw` | Identical `workgroup(1)` physics substep kernel (statically race-free across all legal grids) | `ptx`, `spv`, `metal`, `wgsl` |
| `raytracer_cpu.mlw` | 3-pass ray tracer (`rt_primary`, `rt_reflect`, `rt_pack`) | `x86_64`, `arm64`, `wasm32` |
| `rt_primary_gpu.mlw` | Pass 1 (`workgroup(256)`): primary rays, 5-sphere hit, arena checkerboard, hard shadows, specular | `ptx`, `spv`, `metal`, `wgsl` |
| `rt_reflect_gpu.mlw` | Pass 2 (`workgroup(256)`): 1-bounce mirror reflection over spheres, floor & sky | `ptx`, `spv`, `metal`, `wgsl` |
| `rt_pack_gpu.mlw` | Pass 3 (`workgroup(256)`): exact `floor(clamp(v, 0, 255))` RGBA8 pack via 2-level LUT | `ptx`, `spv`, `metal`, `wgsl` |

## Real-Silicon IEEE-754 Shader Compiler Findings

Achieving **0 differing bits across 69,120,000 pixels (2.21 billion bits)** across CPUs, Wasm, CUDA, Vulkan, Metal, and WebGPU uncovered three real downstream GPU shader-compiler pitfalls that silently break cross-architecture determinism:

1. **Vulkan SPIR-V `OpFDiv` is only 2.5 ULP accurate:**
   On NVIDIA RTX 5070 Ti (Vulkan 1.4.357), `1,175 / 4,096` tested `OpFDiv` operations differed by 1–2 ULP from IEEE-754 correctly-rounded division (`divss` / `fdiv` / `f32.div` / `div.rn.f32`). Replacing floating-point division and `sqrt` with pure multiply-subtract Newton-Raphson (`frcp_pos`, `frcp_01`, `frsqrt_norm`, `frsqrt_disc`) eliminates `OpFDiv` completely while matching IEEE-754 `f32` precision.
2. **Silent FMA contraction in SPIR-V, Naga WGSL->SPIR-V, and default Metal:**
   - Apple `xcrun metal` contracts `a * b + c` into FMA by default; passing `-fno-fast-math -ffp-contract=off` disables contraction cleanly.
   - NVIDIA's Vulkan SPIR-V JIT contracts `OpFMul` + `OpFAdd`/`OpFSub` into `FFMA` whenever SPIR-V `NoContraction` is absent, and also distributes `(x - const) * const` into `FFMA(x, c, -const*c)`.
   - Wrapping multiplications in the pure IEEE-754 algebraic fence `fmul(a, b, nz) = ((a * b) + nz) * (1.0 + nz)` with runtime `nz = -0.0f` (`0x80000000`, the exact IEEE-754 additive identity for all finite floats including `-0.0`) prevents reassociation across `+` and `*`: even if the outer multiply contracts into `FFMA(p, 1.0, c)`, `p * 1.0 + c == p + c` bit-for-bit.
3. **Why 1 ULP matters (chaotic butterfly effect):**
   Adding just **+1 ULP** (`0xbfc2c0cc` -> `0xbfc2c0cd`, `1.19 × 10⁻⁷ m`) to Sphere 0's initial `x` position on Frame 0 produces near-zero visible change through Frame 120 (`0.06%` pixels different), then explodes through glancing sphere-sphere collisions into **~17% differing pixels** (completely different sphere positions and trajectories) by Frame 195–299.

## Verified 7-Target Silicon Parity

Executed live across **300 frames** (`640×360` RGBA8, 1,200 physics substeps, **69,120,000 pixels**, **276,480,000 bytes**, **2,211,840,000 bits**):

| Target | Hardware / Runtime | Frames | Pixels Checked | Bytes Checked | Stream SHA-256 (first 16) | Diff Bits |
| --- | --- | ---: | ---: | ---: | --- | ---: |
| x86-64 ELF64 | AMD Ryzen 9 9950X3D 16-Core Processor | 300 | 69,120,000 | 276,480,000 | `7e1f1ab6bc8b3221` | **0** |
| ARM64 Mach-O | Apple M4 Pro | 300 | 69,120,000 | 276,480,000 | `7e1f1ab6bc8b3221` | **0** |
| Wasm32 | Node v26.13.0 / V8 | 300 | 69,120,000 | 276,480,000 | `7e1f1ab6bc8b3221` | **0** |
| NVIDIA PTX | NVIDIA RTX 5070 Ti (CUDA) | 300 | 69,120,000 | 276,480,000 | `7e1f1ab6bc8b3221` | **0** |
| Vulkan SPIR-V | NVIDIA RTX 5070 Ti (Vulkan 1.4) | 300 | 69,120,000 | 276,480,000 | `7e1f1ab6bc8b3221` | **0** |
| Apple Metal | Apple M4 Pro GPU (Metal strict) | 300 | 69,120,000 | 276,480,000 | `7e1f1ab6bc8b3221` | **0** |
| WebGPU WGSL | Naga -> Vulkan (RTX 5070 Ti) | 300 | 69,120,000 | 276,480,000 | `7e1f1ab6bc8b3221` | **0** |

Full 300-frame RGBA8 stream SHA-256 across all 7 targets:
`7e1f1ab6bc8b322174c5a60c3a19a399c7f3107061c5403493794f4c85a42504`

## Reproducing

```bash
# Build all 28 artifacts, execute all 300 frames on all 7 targets, and verify 0 differing bits:
./run_demo.sh [path/to/mallow] [output_dir]

# Render the 10-second 1080p30 showcase MP4 and 10-frame contact sheet:
python3 render_video.py <output_dir>/out deterministic_raytracer_10s.mp4 deterministic_raytracer_sheet.jpg
```

Requires `cc`, `node`, `spirv-val`, `naga` (or offline cargo cache), an NVIDIA GPU with `libcuda.so.1` and `libvulkan.so.1`, and `ssh mac` (override with `MAC=<host>`) to an Apple silicon Mac with Xcode Metal toolchain. For video rendering, requires Python 3 with `numpy`, `cairo`, `gi` (`PangoCairo`), and `ffmpeg`.
