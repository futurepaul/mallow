# `mallow_paint` (`pkg/paint`)

A small 2D painter for premultiplied RGBA8888 pixels: filled and rounded rectangles, horizontal gradients, image compositing and glyph masks. It uses integer arithmetic only, so every CPU and GPU target gives the same bits.

```blood
let v = mallow_paint.View.new(256, 256)
let dst: Vec<u32> = Vec.filled(256 * 256, 0)
let navy = mallow_paint.rgba(24, 32, 72, 255)
let rose = mallow_paint.rgba(196, 88, 120, 255)
let card = mallow_paint.Rect { x: 32, y: 24, w: 192, h: 200 }
provide { mallow_paint.Paint.Auto } {
    mallow_paint.Paint.linear_grad(mut dst, v.linear_grad(mallow_paint.Rect { x: 0, y: 0, w: 256, h: 256 }, navy, rose))
    mallow_paint.Paint.rounded_rect(mut dst, v.rounded_rect(card, 18, mallow_paint.rgba(255, 255, 255, 230)))
}
```

`Paint.Auto` picks AVX2, baseline x86-64 or ARM64 at run time. Set `MALLOW_CPU_TIER=base` to turn AVX2 off. `Paint.Base` never uses AVX2. `Paint.Scalar` is pure Blood with no FFI. The Blood package links on Linux. The GPU, Wasm32 and Mach-O kernels have test hosts in `verify/`, not Blood layers.

## API

`View.new(width, height)` describes a framebuffer. `view.clip_to(rect)` narrows its clip. Each `View` method builds a `PaintCmd`, and the `Paint` function of the same name draws it.

| `View` method | `Paint` function | Draws |
| --- | --- | --- |
| `fill_rect(rect, color)` | `fill_rect(mut dst, cmd)` | A solid rectangle. Opaque colours are stored without blending. |
| `blend_over(rect, src)` | `blend_over(mut dst, images, cmd)` | An RGBA image from `images: [u32]` |
| `linear_grad(rect, left, right)` | `linear_grad(mut dst, cmd)` | A horizontal gradient between two colours |
| `rounded_rect(rect, radius, color)` | `rounded_rect(mut dst, cmd)` | A rectangle with hard-edged round corners |
| `glyph_blit(rect, mask, ink)` | `glyph_blit(mut dst, masks, cmd)` | An 8-bit coverage mask from `masks: [u8]`, in one colour |

- `Source { off, pitch }` says where an image or mask starts and how long its rows are, in elements.
- `draw(mut dst, cmds, images, masks)` runs a whole display list in order.
- `rgba(r, g, b, a)` turns a straight-alpha colour into a premultiplied pixel.
- `Paint.active_tier()` and `tier_name(tier)` say which kernels are in use.

## Pixel math

A pixel is a `u32`: `R | G << 8 | B << 16 | A << 24`, with R, G and B already multiplied by A. All five primitives end in the same source-over blend, for each of the four channels:

```text
inv_a = 255 - src_a
t     = dst_c * inv_a + 128
out_c = min(255, src_c + ((t + (t >> 8)) >> 8))
```

`(t + (t >> 8)) >> 8` is `round(dst_c * inv_a / 255)` for every pair of bytes. The clamp matters only when a source is not validly premultiplied.

- **Gradient:** `t = floor((x - rect.x) * 65536 / rect.w)`, then `c = (left_c * (65536 - t) + right_c * t + 32768) >> 16`. Clipping does not move the ramp. `t` never reaches 65536, so the last column stops just short of `right`.
- **Rounded corners:** a pixel is drawn when its centre is inside the corner circle, `dx * dx + dy * dy <= r * r`. The kernels double every length to stay in integers. `r` is at most half of either side. There is no antialiasing.
- **Glyphs:** the ink is scaled by coverage first, `s_c = round(ink_c * coverage / 255)`, and then blended.

## Contract

A command that breaks one of these rules draws nothing:

- `width`, `height`, the clip edges, `w`, `h`, `radius` and `src_pitch` are at most 32767, and `src_off` is below 2^30.
- The clip lies inside the framebuffer, and `width * height <= dst.len`.
- For images and masks, `h >= 1`, `w <= src_pitch`, and `src_off + (h - 1) * src_pitch + w` is at most the source length.

`x` and `y` are signed, so shapes may hang off any side. `dst` must not overlap a source.

## GPU kernels

The five operation shaders (`*_gpu.mlw`) import [`shaders/paint_gpu.mlw`](shaders/paint_gpu.mlw), a shared helper module. Each operation shader holds one `gpu proc`, `paint_<op>_rgba8_gpu`, and builds as PTX, SPIR-V, Metal and WGSL. `verify/cuda.c`, `verify/vulkan.c` and `verify/metal.m` are complete hosts.

- Bind `dst`, then the image or mask if there is one, then a buffer with one `PaintCmd`.
- Dispatch `clip_y1 - clip_y0` workgroups of 256 lanes. Each group draws one row.
- Masks are the same bytes as on the CPU, four to a little-endian `u32`. Pad the last word. The bounds check counts that padding as part of the mask.
- Finish each command before the next one starts: a barrier on Vulkan, a serial encoder on Metal, one stream on CUDA.

## Bit-exact verification

```sh
pkg/paint/verify_all_targets.sh [MALLOW]
```

The script builds every kernel with an empty `PATH` and no external checker, draws the same scenes on every target, and compares each frame with `Paint.Scalar` using `cmp`. A target that is missing fails the run. It needs an NVIDIA GPU and `ssh mac`.

- **UI:** a 256×256 app window made of 42 commands. 65,536 pixels, 262,144 bytes. SHA-256 `bac9f9c71269bc3202f037d3c31684e693785f6048b07f92dfe8938c404a7ab6`.
- **Fuzz:** 2,000 random commands on a 61×47 and a 523×9 framebuffer, compared after every command. 6,654,000 pixels, 26,616,000 bytes. SHA-256 `3b37ae049632b08098f337137a1b30ec5ed8c6adde284f36954fdabe6b2d2053`.

Results from 2026-12-31:

| Target | Ran on | Bytes different | UI scene, median µs |
| --- | --- | ---: | ---: |
| Pure Blood, `Paint.Scalar` | Ryzen 9 9950X3D | reference | 1867.9 |
| Blood, `Paint.Auto` (AVX2) | Ryzen 9 9950X3D | 0 | 421.4 |
| x86-64 base ELF | Ryzen 9 9950X3D | 0 | 779.0 |
| x86-64 AVX2 ELF | Ryzen 9 9950X3D | 0 | 419.3 |
| ARM64 Mach-O | Apple M4 Pro | 0 | 682.0 |
| Wasm32 | Node 26.13.0, V8 14.6 | 0 | 3068.0 |
| PTX | RTX 5070 Ti, CUDA | 0 | 63.0 |
| SPIR-V | RTX 5070 Ti, Vulkan 1.4.357 | 0 | 96.7 |
| Metal | M4 Pro GPU | 0 | 379.0 |
| WGSL | RTX 5070 Ti, Vulkan 1.4.357 | 0 | 99.7 |

The SPIR-V modules also pass `spirv-val`. WGSL is validated by naga 31.0.1, which then translates it to SPIR-V for the live run. It has not been run in a browser.

A time covers all 42 commands, from the first call until the CPU sees the frame finished. It leaves out copying the framebuffer to and from the GPU. It is the median of 1,001 rounds, or 101 for the two Blood rows. The machines were not otherwise idle, so read the times as rough. The AVX2 tier has no gradient kernel, so it runs the baseline one.

## What is proved and what is tested

Lean checks the machine code or shader text of every kernel for memory safety, and the CPU kernels for stack use and ABI rules as well. For compared procedures, [CFG-TV](../../docs/verification.md#translation-validation-cfg-tv-and-return-values) checks scalar control flow and supported native integer SIMD operations against IR. [GPU race proofs](../../docs/verification.md#write-and-read-write-races) apply within a launch. The host must order separate commands. The dispatcher in `vendor/` is generated and tested, not proved.

Pixels are covered by tests:

- `blood test` compares `Scalar`, `Base` and `Auto` on random and edge-case commands, and checks `Scalar` against pixels worked out by hand.
- `guard_test.c` draws 40,000 random commands at both x86-64 tiers, on buffers next to unmapped pages, against a separate C version of the formulas.
- `verify_all_targets.sh` covers the other targets, with guard words around the framebuffer.

## Rebuilding

`blood build` and `blood test` compile the sources in `vendor/` and need no extra step. After changing a `.mlw` kernel, `pack.tiers` or the compiler, run:

```sh
pkg/paint/build_pack.sh            # check only: fails if vendor/ is stale
pkg/paint/build_pack.sh --update   # replace the generated files in vendor/
```

It checks that `vendor/*.S` assembles to the Lean-checked machine code, then runs `guard_test.c`. Set `MALLOW` to use another compiler binary.

| Path | Contents |
| --- | --- |
| `src/` | API, scalar reference, layers, test scenes and tests |
| `kernels/` | CPU kernels. `paint_cpu.mlw` builds for x86-64, ARM64 and Wasm32. |
| `shaders/` | Five `*_gpu.mlw` operation shaders and their shared helper module `paint_gpu.mlw` |
| `verify/` | Hosts for each target, and the Blood program that writes the scenes |
| `vendor/` | Written by `mallow pack` |
