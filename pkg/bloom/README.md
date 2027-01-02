# `mallow_bloom` (`pkg/bloom`)

Self-contained Mallow standard library package providing **0-`unsafe`** RGBA `f32` optical bloom, Moffat-PSF binomial pyramid, and Dual-Kawase 13-tap upscale kernels matching Bloodshot's `bloom.c` hot loops with **runtime CPU dispatch** for Blood and C11:

- `mw_bloom_psf_h_b8_row_f32` — horizontal 9-tap binomial B8 filter (`[1, 8, 28, 56, 70, 56, 28, 8, 1] / 256`)
- `mw_bloom_psf_v_b8_row_f32` — vertical 9-tap binomial B8 filter (`[1, 8, 28, 56, 70, 56, 28, 8, 1] / 256`)
- `mw_bloom_psf_reduce_v_b9_row_f32` — vertical 10-tap binomial B9 2× downsample (`[1, 9, 36, 84, 126, 126, 84, 36, 9, 1] / 512`)
- `mw_bloom_blend_lerp_rgba_f32` — Dual-Kawase RGBA lerp blend (`dst[i] += (src[i] - dst[i]) * k`, `k = (k_rgb, k_rgb, k_rgb, k_a)`)
- `mw_bloom_expand_tap13_row_f32` — Dual-Kawase 13-tap 2× upscale + RGBA lerp blend

## Hardware tiers and verification

| Tier | Source | Target | Bounds Proved (Front End) | Stack | Verification |
| --- | --- | --- | ---: | ---: | --- |
| **NVIDIA PTX GPU** | `bloom_ptx_{psf_h,psf_v,reduce_v,blend,expand13}.mlw` | `ptx` | **51/51 (100%)** | 0 B | Lean-certified PTX, CFG-TV 1/1 per kernel |
| **AVX-512** | `bloom_avx512.mlw` | `x86_64(+avx2, +fma, +bmi2, +avx512f, +avx512bw)` | **286/286 (100%)** | 0 B | 0 unsafe, 0 assumptions. Ships as Lean-checked bytes |
| **AVX2+FMA3** | `bloom_avx2.mlw` | `x86_64(+avx2, +fma, +bmi2)` | **307/307 (100%)** | 0 B | 0 unsafe, 0 assumptions. Ships as Lean-checked bytes |
| **Base (SSE2 Scalar)** | `bloom_base.mlw` | `x86_64` (zero AVX/FMA/BMI2) | **66/66 (100%)** | 0 B | 0 unsafe, 0 assumptions. Ships as Lean-checked bytes |
| **C11 Baseline / Blood Scalar** | `vendor/api.c` / `src/scalar.blood` | Any OS / arch / Wasm | Not proved | — | Portable fallback, and the reference in tests |

### What Lean checks

- **Kernel code.** `mallow pack` certifies every CPU tier and the GPU blend in process and refuses to write anything if one fails. `build_pack.sh` builds the other four GPU kernels with `mallow build --deny-unsafe`, which runs the same check. They filter whole images and have no CPU counterpart with the same signature, so the dispatcher does not choose between them. Lean checks the exact machine code for memory safety, stack use and ABI rules.
- **Translation.** For compared procedures, [CFG-TV](../../docs/verification.md#translation-validation-cfg-tv-and-return-values) checks scalar control flow, supported native integer SIMD and scalar IEEE-754 operations against IR. Guard and differential tests compare results with a reference, including packed floating-point SIMD and any approximate GPU math.
- **Shipped `vendor/bloom_*.S` files.** Each one spells out the bytes of a Lean-checked object as `.byte` data, so no instruction is re-encoded. The assembler still builds the object file around them. `build_pack.sh` compares the assembled `.text` with the archive.
- **CPU dispatch.** `vendor/bloom_pack_dispatch.c` is generated. It checks CPUID and XGETBV before it calls a SIMD tier. It also references an ABI fingerprint from each tier, so a kernel rebuilt with another signature fails to link. The generator is tested, not proved.
- **GPU kernels.** Lean checks the PTX text for in-bounds accesses, termination and matching barriers within a workgroup. [`Core/RaceFree.lean`](../../lean/MallowCert/Core/RaceFree.lean) rules out global write/write and read/write races for statically separated accesses and shared-memory races within each barrier epoch. `ptxas` and the CUDA driver are trusted.
- **[Launch scope](../../docs/verification.md#write-and-read-write-races).** Expand covers all legal grids. The other four kernels cover up to three workgroups. The host must supply true lengths, disjoint writable buffers and 16-byte alignment. Respect the reported limits and use `verify --launch` for a concrete grid outside that scope.
- **GPU launcher.** `vendor/gpu_dispatch.c` is handwritten and trusted. It uploads buffers and launches the kernels.

### 16-byte alignment on the GPU

The GPU kernels read and write pixels 16 bytes at a time, and such a read needs a 16-byte aligned address. `mallow pack` infers this from the kernel and calls it `requires_align16`. There are two checks:

- For `mw_bloom_blend_lerp_rgba_f32_auto`, the generated dispatcher tests the host pointers before it calls the GPU runner. If one is misaligned, the call runs on the CPU.
- `vendor/gpu_dispatch.c` tests the device pointers before every launch. If the test fails, `_auto` uses the CPU and the `_gpu` functions return 0.

See the [trust ledger](../../docs/verification.md) for the full list.

## Blood DI Usage (`mallow_bloom.BloomRgba`)

```blood
namespace app

fn blend(mut dst: [f32], src: [f32], k_rgb: f32, k_a: f32) needs { mallow_bloom.BloomRgba } {
    mallow_bloom.BloomRgba.blend_lerp_rgba(mut dst, src, k_rgb, k_a)
}

pub fn main() -> u8 {
    // Swap `BloomRgba.Auto` <-> `BloomRgba.Scalar` (or `Base` / `Avx2` / `Avx512`) in one line:
    provide { mallow_bloom.BloomRgba.Auto } {
        // blend(mut dst, src, 0.35f32, 0.75f32)
        0
    }
}
```

## Multi-Tier Timings (AMD Ryzen 9 9950X3D)

Median of 9 full-frame passes (`1920×1080` RGBA `f32` = 33.18 MiB; `expand_tap13` upscales `960×540 -> 1920×1080`). These runs predate `mallow pack`: they used compiler assembly text, the handwritten dispatcher and an AVX1 base tier. They have not been repeated:

| Kernel | Base (AVX1 Scalar, replaced) | AVX2 + FMA3 | AVX-512 (ZMM) | AVX-512 vs Base |
| --- | ---: | ---: | ---: | ---: |
| `mw_bloom_psf_h_b8_row_f32` | 12.34 ms | 2.70 ms | **2.50 ms** | **4.9×** |
| `mw_bloom_psf_v_b8_row_f32` | 14.71 ms | 3.94 ms | **3.54 ms** | **4.2×** |
| `mw_bloom_psf_reduce_v_b9_row_f32` | 9.14 ms | 2.45 ms | **1.68 ms** | **5.4×** |
| `mw_bloom_blend_lerp_rgba_f32` | 2.47 ms | 3.08 ms | **1.42 ms** | **1.7×** |
| `mw_bloom_expand_tap13_row_f32` | 19.89 ms | 3.57 ms | **3.32 ms** | **6.0×** |

## Building and checking

`blood build` and `blood test` need no extra step. They compile the sources in `vendor/`.

Run `build_pack.sh` after you change a `.mlw` kernel, `pack.tiers` or the compiler:

```sh
scripts/build.sh                      # from the repository root: builds target/mallow
pkg/bloom/build_pack.sh              # check only: fails if vendor/ is stale
pkg/bloom/build_pack.sh --update     # replace the generated files in vendor/
pkg/bloom/build_pack.sh --update /tmp/bloom_pack  # also keep the Lean-checked archive
```

Set `MALLOW` to use another compiler binary. The script:

1. certifies every kernel and builds `libbloom_pack.a`
2. compares the generated files with `vendor/`
3. assembles `vendor/*.S` and compares the machine code with the archive
4. runs `guard_test.c` at every CPU tier, linked with the archive and then with `vendor/`: 970 guard-page calls per run, plus every GPU kernel against a reference if there is a GPU

Archives are never committed.

| File | Written by |
| --- | --- |
| `vendor/bloom_{base,avx2,avx512}.S`, `vendor/bloom_ptx_blend.ptx` | `mallow pack` |
| `vendor/bloom_pack.h`, `vendor/bloom_pack_dispatch.c` | `mallow pack` |
| `vendor/bloom_ptx_{psf_h,psf_v,reduce_v,expand13}.ptx` | `mallow build`, run by `build_pack.sh` |
| `vendor/bloom_ptx_embed.h` | `build_pack.sh`, from the `.ptx` files |
| `pack.tiers` | hand: one `--tier` argument per line |
| `vendor/api.c` | hand: public C functions, scalar C fallback, the GPU blend runner, slice length checks for the GPU PSF |
| `vendor/gpu_dispatch.c` | hand: CUDA loading, buffers and launches |
| `src/*.blood`, `include/mallow_bloom.h` | hand |
