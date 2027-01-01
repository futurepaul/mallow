# Targets

- [The eight outputs](#the-eight-outputs) · [Calling conventions](#calling-conventions) · [x86-64](#x86-64) · [ARM64](#arm64) · [Wasm32](#wasm32)
- [Portable GPU subset](#portable-gpu-subset) · [What the host must do](#what-the-host-must-do) · [Check one exact launch](#check-one-exact-launch)
- [C, Rust and Blood](#c-rust-and-blood) · [Packages](#packages)

## The eight outputs

| Output | Command | Lean checks | `verify` reads it |
| --- | --- | --- | :---: |
| x86-64 ELF64 `.o` | `--emit elf` | Machine code, encoding determinism, stack, saved registers, CFG-TV (incl. SIMD scalar), and `MWT2` return values | yes |
| x86-64 or ARM64 static library `.a` | `--emit staticlib` | The object inside | no |
| ARM64 ELF64 `.o` | `--target arm64 --emit elf` | Machine code, stack, saved registers, CFG-TV (incl. SIMD scalar), `bounded(fuel)`, `volatile`, `secret` | yes |
| ARM64 Mach-O `.o` | `--target arm64 --emit macho` | The same, for macOS | yes |
| Wasm32 `.wasm` | `--emit wasm` | Module bytes, bounds guards, CFG-TV, `bounded(fuel)`, `volatile` | yes |
| NVIDIA `.ptx` | `--emit ptx` | PTX text: bounds, termination, barriers, global WW/RW & shared-epoch races | yes |
| Vulkan SPIR-V `.spv` | `--emit spv` | SPIR-V binary: bounds, termination, barriers, global WW/RW & shared-epoch races | no |
| Metal `.metal`, WebGPU `.wgsl` | `--emit metal`, `--emit wgsl` | Shader text: bounds, termination, barriers, global WW/RW & shared-epoch races | no |

- `--emit gas` prints assembly after Lean accepts the code. Your assembler is then trusted.
- `--emit asm` prints an uncertified listing for reading.
- The four GPU formats all start from `target ptx;`. Choose with `--emit`.

## Calling conventions

A `slice`, `mut slice` or `pool` is two arguments: a pointer, then a length in **elements**. `ptr<L>` is one pointer.

| | x86-64 Linux (SysV) | ARM64 Linux | ARM64 macOS | Wasm32 |
| --- | --- | --- | --- | --- |
| Integer and pointer registers | 6: `rdi rsi rdx rcx r8 r9` | 8: `x0`–`x7` | 8: `x0`–`x7` | Wasm parameters |
| Float registers | 8: `xmm0`–`xmm7` | 8: `v0`–`v7` | 8: `v0`–`v7` | Wasm parameters |
| Extra arguments | Stack, 8-byte slots | Stack, 8-byte slots | Stack, packed to natural size | none |
| Slice length | `u64` | `u64` | `u64` | `i32` |
| Broken `requires` | `ud2` | `brk #1` | `brk #1` | `unreachable` |

The two words of a slice are placed one by one, so a slice can be split between the last register and the stack. The rules are Lean tables in [`Core/Abi.lean`](../../../lean/MallowCert/Core/Abi.lean), proved not to overlap and compared with Clang. That file also has a Windows x64 table. **There is no Windows output yet.**

## x86-64

- `target x86_64;` alone is the SSE2 baseline and runs on every x86-64 CPU. Each feature you add is a promise about the caller's CPU. Use `mallow pack` to dispatch at run time.
- `--hermetic`, `par for`, `--emit-cert`, `verify --cert` and `export-lean` exist only here. `bounded(fuel)` and `volatile` work on x86-64, ARM64 and Wasm32; `secret` (constant-time) works on x86-64 and ARM64.
- `v256` and `v512` code ends with `vzeroupper;`.

## ARM64

- One source builds for both `--emit elf` and `--emit macho`.
- Scalar code, layouts, pools, hardware crypto (`+aes`, `+sha2`), and NEON SIMD (`ldr`/`str` Q, 27 NEON ops, `+dotprod`, `+i8mm`) certify in safe procs.
- CFG-TV compares scalar control flow, bounds, calls, spills, and addresses (including inside NEON procs) against the IR on both ELF64 and Mach-O.
- The checker learns less than x86-64's from a masked index: it rejects `t[j & 255]` after `requires t.len >= 256`. Write `t[j % t.len]`, or guard the masked value with an `if`.
- `--allow-unsafe` works for ELF, Mach-O and static libraries.

## Wasm32

- Every access is guarded at run time, and Lean proves the guard is there. Don't expect the "no bounds checks" of the native targets.
- Slices are `(i32 pointer, i32 length)` in the exported memory.

## Portable GPU subset

SPIR-V, Metal and WGSL accept less than PTX. The file must have:

- exactly one `gpu proc`, with only storage-buffer parameters. No scalars: put them in a buffer.
- `u32` or `f32` elements, or a `layout` of only those
- `.x` of the built-in IDs, `shared` arrays of `u32`, `barrier()` and the five `u32` atomics
- structured `if` (including values merged out of `if`/`else`), scalar `inline proc` returns, and `for k in a..b` with at most one value carried between iterations
- `+ - *`, `& | ^`, checked shifts and guarded integer division, comparisons, and `/` on `f32`
- no `select`, `min`, conversions such as `f32(i)`, or math functions
- no early `return`, non-inline helper calls, `while`, vec4 or Tensor Cores

| Limit | SPIR-V | Metal | WGSL |
| --- | ---: | ---: | ---: |
| Lanes per workgroup | 1,024 | 1,024 | 256 |
| Storage buffers | | 15 | 8 |
| Workgroup memory | | 32 KiB | 16 KiB |

Output is limited to 128 KiB. Prefer building all four from one file, as [`gpu_add.mlw`](../examples/gpu_add.mlw) does: all four GPU backends share `Core/RaceFree.lean` for global WW/RW and shared-epoch races, and SPIR-V, Metal and WGSL enforce the stricter all-launches check (PTX still accepts kernels where at least one small launch is race-free; use `--launch grid.ptl1` to verify a specific PTX grid).

## What the host must do

The proof assumes a correct launch. Nothing on the GPU checks it, and a wrong length is undefined behavior.

1. Pass the true length of every buffer, in elements.
2. Keep writable buffers separate from every other buffer.
3. Meet each `requires` clause, for lengths and for scalars.
4. PTX: start every buffer on a 16-byte boundary. `check --assumptions` lists the ones that vec4 accesses depend on, as `requires_align16`.
5. PTX: load the exact text that was checked. It is PTX 8.5 for `sm_80`, so the GPU needs compute capability 8.0 or newer. A T4 refuses it.

| Format | Arguments, in declaration order | Entry point |
| --- | --- | --- |
| PTX | For each buffer a `u64` address and a `u64` length, then the scalars. The compiler refuses a scalar declared before a buffer. | The proc's name, workgroup size fixed with `.reqntid` |
| SPIR-V | Descriptor set 0, binding 0, 1, 2 and so on. Lengths come from the buffer sizes. | The proc's name, Vulkan 1.1 or newer |
| Metal | Buffers at 0 to n-1, then their lengths as `u32` constants at n to 2n-1. Dispatch whole threadgroups. | The proc's name |
| WGSL | `@group(0)`, bindings 0 to n-1. Lengths come from `arrayLength`. | The proc's name |

Round the grid up, `groups = (n + 63) / 64` for `workgroup(64)`, and guard `global_id.x` in the kernel.

## Check one exact launch

A PTX build proves writes apart for every legal launch of up to three workgroups, or else that some race-free launch exists. To cover your real grid:

```sh
mallow verify k.ptx --against k.mlw --launch grid.ptl1
```

`grid.ptl1` is little-endian: the magic `0x314C5450` as `u32`, the number of workgroups as `u32`, a `u32` count and then `[base: u64, length: u64]` for each buffer, a `u32` count and then `u64` bits for each scalar, both in declaration order. If Lean accepts it, that launch is memory-safe, meets the launch contract and has no write races. Kernels with atomics, or with indices loaded from memory, are refused.

## C, Rust and Blood

```sh
mallow bindgen --c f.mlw -o f.h --c-abi-asm f_abi.s
mallow bindgen --rust f.mlw -o f.rs
mallow bindgen --blood --namespace app.kernels --service Kernels --lib f -o f.blood f.mlw
```

- **C:** call `mw_<name>` with slice structs. It asserts `requires` before the call. The header links against an `__mw_abi_*` symbol, so a stale header fails at link time. The symbol comes from the `staticlib`, or from `f_abi.s`.
- **Rust:** safe wrappers take `&[T]` and `&mut [T]`, so the borrow checker covers aliasing.
- **Blood:** a `shareable extern service` with `checked_` wrappers.

[`examples/interop/`](../../../examples/interop/README.md) has one kernel called from all three, with build files to copy.

## Packages

`mallow pack --vendor` builds AVX-512, AVX2, baseline, ARM64 and scalar tiers into one library. It writes the bytes Lean accepted as `.S` files, plus a C dispatcher that checks the CPU. Before writing a kernel, see whether [`pkg/`](../../../pkg/README.md) already has it: byte addition, search, audio, blur, bloom and film grading.
