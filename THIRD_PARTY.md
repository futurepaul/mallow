# Third-party notices

[Mallow's MIT license](LICENSE) covers Mallow contributions. Preserve the
notices below with the relevant source and generated code. A compiler release
also needs the [binary distribution materials](#binary-distribution-checklist).
Running the compiler alone does not link its verifier into a kernel.

## Source and data in this tree

### Assemblium

[Assemblium](https://github.com/abedelez/assemblium/blob/HEAD/LICENSE)
(MIT) is the source of assembly routines ported to Mallow and the reference
for related tests. The following paths are relative to
`tests/corpus/examples/assemblium/`.

| Files | Upstream areas and data |
| --- | --- |
| `abi.mlw`, `sys.mlw`, `mem.mlw`, `util_str.mlw`, `util_url.mlw`, `test_native.mlw` | ABI and syscall definitions, memory, strings, URLs and native tests |
| `cli_markdown.mlw`, `dom_codec.mlw`, `dom_core.mlw` | CLI Markdown, HTML, Base64 and hex tables, DOM |
| `net_dns.mlw`, `net_http.mlw`, `net_inflate.mlw` | DNS, HTTP byte classes, RFCs 1950–1952, Huffman tables, CRC-32 and Adler-32 |
| `render_fb.mlw`, `render_layout.mlw` | Framebuffer, bitmap text and layout |
| `render_gif.mlw`, `render_jpeg.mlw`, `render_png.mlw` | GIF/LZW, JPEG T.81 (including Loeffler/IJG fixed-point IDCT constants), PNG filters and Huffman codes |

The HTTP, framebuffer and layout ports also appear in
`showcases/malssemblium/kernels/net_http.mlw`, `render_fb.mlw` and
`render_layout.mlw` in the same directory. Both copies of `render_fb.mlw`
embed the same 768-byte `font8x8` table. The port credits Assemblium's
`fb.asm` and `font.asm`, but the original glyph source and any separate font
terms are unconfirmed. Verify the glyph rights or replace the table before
redistributing those files or their compiled forms.

Related references under `tests/corpus/examples/` include
`cross/base64.mlw`, `gpu_offload.mlw` (PNG Up and a gpucc-inspired ASCII
classifier), `http/http_proactor.mlw` and `http/http_server.mlw` (server
interfaces). The JPEG reference identifies the Independent JPEG Group's
algorithm. No separate libjpeg source or library was found in the tree.

### Bloodshot and colour processing

[Bloodshot](https://github.com/anomalyco/bloodshot/blob/dev/LICENSE) (MIT)
provides the Linux reference routines for these implementations. The same
credits apply to the CPU variants, scalar checks and generated assembly,
PTX and embedded PTX headers in each package.

- `pkg/blur/blur_base.mlw`, `blur_avx2.mlw`, `blur_avx512.mlw`,
  `blur_ptx_h.mlw` and `blur_ptx_v.mlw` implement separable Gaussian passes
  matching `layer_blur.h`.
- `pkg/bloom/bloom_base.mlw`, `bloom_avx2.mlw`, `bloom_avx512.mlw` and
  `bloom_ptx_*.mlw` follow `bloom.c` for Moffat point spread, binomial
  reduction and Dual Kawase blending and 13-tap expansion.
- In `pkg/cinema/`, `cinema_base.mlw`, `cinema_avx2.mlw`, `cinema_avx512.mlw`,
  `src/scalar.blood`, `cinema_ptx_grade_bgra.mlw`, `cinema_ptx_glow_down.mlw`
  and `cinema_ptx_load.mlw` target `src/linux/optics.h` and `layer.c`.
  IEC 61966-2-1 defines the sRGB transfer function. The polynomial fit
  follows Bloodshot. The 256-entry decode table is supplied by the caller.
  The grain hash uses Chris Wellons' [lowbias32](https://github.com/skeeto/hash-prospector)
  constants (Unlicense), also in `guard_test.c` and `benchmarks/colab/film_bench.c`.
- `pkg/cinema/cinema_ptx_neg_glow.mlw` and `pkg/cinema/cinema_ptx_develop_agx.mlw`
  follow [Bloodshot's negative.c](https://github.com/anomalyco/bloodshot/blob/dev/src/linux/negative.c).
  The latter implements inset/outset matrices, log allocation, sigmoid,
  gamma and hue handling for the Blender 5.2 OpenColorIO AgX Base Rec.1886
  target. [Blender's configuration](https://github.com/blender/blender/blob/main/release/datafiles/colormanagement/config.ocio)
  credits Troy Sobotka, Zijun Eary Zhou, Mark Faderbauer and Sakari Kapanen.
  The generated copies are `pkg/cinema/vendor/cinema_ptx_develop_agx.ptx` and
  `pkg/cinema/vendor/cinema_ptx_embed.h`. No Blender or OpenColorIO library,
  configuration or .cube file is bundled. The reference identifies the
  transform, without granting rights to redistribute those separate assets.

### MIT notices for the ports and reference implementations

The following MIT terms apply separately to Assemblium and to Bloodshot
and Blood (including any incorporated Blood runtime or standard library).

```text
Copyright (c) 2026 Assemblium Contributors
Copyright (c) 2026 Anomaly

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

## Algorithms, formats and tests

These are algorithm or interoperability references. No separate upstream
source distribution was identified for the following implementations.

- `pkg/audio/audio_base.mlw` and its SIMD and PTX variants implement mixing,
  ducking, clipping, sum of squares and direct FIR with caller coefficients.
  `pkg/bytes/add_base.mlw` and its variants implement byte addition.
  `pkg/search/search_base.mlw` and `pkg/search/search_arm64.mlw` use repeated
  byte masks for word-at-a-time search. `pkg/search/bench_kernels.c` benchmarks
  against libc. `showcases/mgrep/package.blood` uses the local search package.
- `pkg/paint/kernels/paint_math.mlw`, `paint_cpu.mlw` and `paint_avx2.mlw`
  implement integer raster operations including Porter–Duff source-over.
  `pkg/paint/src/scene.blood` uses Marsaglia's xorshift32. The HTML byte
  classes and blend arithmetic in `examples/lean_spec_demo/demo.mlw` are
  checked against `examples/lean_spec_demo/BumperCars.lean`.
- `compiler/src/fuzz/mw_gen.blood` credits vx-lang/Vx's vx-gen for the
  decision-list idea and uses SplitMix64. FNV-1a appears in
  `lean/MallowCert/Arm64Mach.lean`, `lean/MallowCert/Mach.lean`,
  `showcases/mallow-httpd/kv_store.mlw` and `tests/corpus/web_kv_server/kv_store.mlw`.
  `showcases/mallow-httpd/raytracer.mlw` embeds a sine table. The shaders in
  `showcases/mallow-httpd/www/raytracer_webgpu.wgsl` and `showcases/malssemblium/assets/raytracer_webgpu.wgsl`
  use Schlick's Fresnel approximation.
- `tests/corpus/switchblade_fast_search.mlw` (byte classes) and
  `tests/corpus/switchblade_search.mlw` exercise search and scoring through
  `compiler/src/emit/switchblade_bindgen_tests.blood`. `tests/corpus/dom_codec.mlw`
  contains Base64 and hex tables. `tests/corpus/examples/gpu_inference.mlw`
  implements RMSNorm and SwiGLU. `tests/scalar_float/oracle.c` provides
  a host floating-point reference.
- The machine descriptions in `lean/MallowCert/` and emitters in
  `compiler/src/isa/` and `compiler/src/emit/` use x86-64, AArch64, WebAssembly,
  PTX, SPIR-V, WGSL, Metal, ELF, Mach-O and ABI definitions. Linux syscall
  and seccomp BPF values appear in `pkg/jit/edge/linux_jit_syscalls.mlw`,
  `lean/MallowCert/Core/SeccompBpf.lean` and `pkg/jit/src/seccomp_gen.blood`.
  Package `vendor/` directories contain Mallow output and host glue.
  The build scripts identify generated files. No precompiled archives,
  third-party SDK headers or driver binaries were found among tracked files.

## Compiler and JIT link inputs

`scripts/build.sh` runs `lean/build_static_lib.sh` and Blood.
`lean/lean-toolchain` pins Lean 4.37.0. `lean/lakefile.lean` builds the local
checker and `lean/lake-manifest.json` lists no external Lake packages.
The script stages Lean headers and static archives in untracked
`compiler/vendor/`. Both `compiler/package.blood` and `pkg/jit/package.blood`
request the libraries below. `compiler/csrc/mw_cert.c` bridges the verifier
(`libmwlean.a`) to Blood. `pkg/jit/build.sh` also builds the bridge as
`libmwcert.a`.

| Component | Role and terms |
| --- | --- |
| [Blood 0.0.26](https://github.com/anomalyco/blood/blob/v0.0.26/LICENSE) | MIT, Anomaly. Build tool and any runtime or standard library code emitted into programs. Check its [third-party notices](https://github.com/anomalyco/blood/blob/v0.0.26/THIRD-PARTY-NOTICES.md), including Unicode License V3 for included Unicode data. |
| [Lean 4](https://github.com/leanprover/lean4/blob/v4.37.0/LICENSE) | Apache-2.0. Lake builds the checker. Headers, Init, Std and leanrt supply native code. The Linux leanrt archive inspected also contains [mimalloc](https://github.com/microsoft/mimalloc/blob/dev/LICENSE) (MIT, Microsoft and Daan Leijen). |
| [LLVM](https://llvm.org/LICENSE.txt) | libc++, libc++abi and libunwind, Apache-2.0 WITH LLVM-exception. Preserve applicable legacy and component notices from the build. |
| [GNU GMP](https://gmplib.org/) | libgmp, LGPL-3.0-or-later OR GPL-2.0-or-later for GMP 6. Lean's distribution lists LGPLv3. See below. |
| [libuv](https://github.com/libuv/libuv/blob/v1.x/LICENSE) | MIT, libuv project contributors. Include applicable bundled component notices. |
| [CaDiCaL](https://github.com/arminbiere/cadical) | MIT. Use the author notices in the matching Lean distribution for the solver archive. |
| Linux system libraries | dl, pthread, m and libc. GNU libc is generally LGPL-2.1-or-later. Check the actual platform and any redistributed runtime files. |

### Binary distribution checklist

1. Record the exact toolchains, archive versions, build flags and link map
   for each artifact. An archive on the link line may contribute only some
   members. A dynamic dependency listing cannot identify static code.
2. Include Mallow's license, these notices, Lean's `LICENSE` and `LICENSES`,
   applicable Apache NOTICE files, modification notices, and the matching
   component licenses and copyright notices. Collect libuv, mimalloc and
   Blood notices separately where needed. Links alone are insufficient.
3. **For static GMP under LGPLv3**, prominently state that the program uses
   GMP under the LGPL. Include the GNU GPLv3 and LGPLv3 texts. If the program
   displays copyright notices, include GMP's notice and direct users to both
   licenses there. Permit modification of the library portions and reverse
   engineering for debugging those modifications.
4. Follow [LGPLv3 §4](https://www.gnu.org/licenses/lgpl-3.0.html#section4)
   and [GPLv3 §6](https://www.gnu.org/licenses/gpl-3.0.html#section6).
   Supply Minimal Corresponding Source (including matching GMP source,
   changes and build scripts) and Corresponding Application Code in a form
   and under terms allowing relinking with modified GMP. A practical package
   includes the other required objects or rebuildable sources, exact link
   commands and any required installation information. Test the relink.
   A replaceable, interface-compatible shared library can satisfy §4(d)(1)
   in a different build. Choosing GMP's GPL option requires evaluating and
   satisfying GPL terms for the combined work.

## Optional integrations and benchmarks

- `benchmarks/ffmpeg_checkasm/bench_ffmpeg.sh` relinks an external
  [FFmpeg](https://ffmpeg.org/legal.html) checkasm build using GNU ld wrapping.
  `mw_ffmpeg_wrap.c` adapts the ABI for `mw_audiodsp.mlw`, `mw_llviddsp.mlw`
  (Sklansky prefix sums) and `mw_pngdsp.mlw` (PNG Paeth, also in
  `examples/paeth_select.mlw`). The harness and FFmpeg libraries are external.
  Check the actual objects and configuration before sharing that executable.
  FFmpeg defaults to LGPL-2.1-or-later, with GPL, version 3 or nonredistributable
  configurations possible.
- `benchmarks/bloodshot/bench_bloodshot.sh` uses a separate Bloodshot
  checkout, films and FFmpeg installation. Check codec terms including
  libx264 if shipping those tools. `benchmarks/colab/llm_remote.sh` fetches
  llama.cpp (MIT) and separate SmolLM2, Qwen2.5-Coder and Qwen3 GGUF files.
  Check the pinned model cards and conversion terms before redistribution.
- `compiler/csrc/mw_cuda_shim.c` and package GPU dispatchers dynamically
  load NVIDIA's CUDA driver (NVIDIA terms). `pkg/paint/verify/` also uses
  CUDA, Vulkan, Metal and JavaScript hosts. Driver and SDK terms apply
  separately. Clang, GNU binutils, QEMU, Node/V8, Naga and SPIRV-Tools
  are external build or validation tools.
- `showcases/malssemblium/build.sh` and `package.blood` link wgpu-native
  (MIT OR Apache-2.0, static, audit its Rust dependencies), Wayland client,
  xkbcommon (permissive X11/MIT-family notices) and libpng16 (libpng license).
  Retain the xdg-shell XML notices with generated Wayland bindings.
  `showcases/mallow-httpd/build.sh` uses the system C toolchain.
  `examples/interop/rust/Cargo.toml` declares no external crates.
