# Targets

- [The eight outputs](#the-eight-outputs) · [Calling conventions](#calling-conventions) · [x86-64](#x86-64) · [ARM64](#arm64) · [Wasm32](#wasm32)
- [Portable GPU subset](#portable-gpu-subset) · [What the host must do](#what-the-host-must-do) · [Check one exact launch](#check-one-exact-launch)
- [C, Rust and Blood](#c-rust-and-blood) · [Packages](#packages)

## The eight outputs

| Output | Command | Lean checks | `verify` reads it |
| --- | --- | --- | :---: |
| x86-64 ELF64 `.o` | `--emit elf` | Machine code, encoding determinism, stack, saved registers, CFG-TV, `bounded(fuel)`, `volatile`, `secret` | yes |
| x86-64 or ARM64 static library `.a` | `--emit staticlib` | The object inside | no |
| ARM64 ELF64 `.o` | `--target arm64 --emit elf` | Machine code, encoding determinism, stack, saved registers, CFG-TV, `bounded(fuel)`, `volatile`, `secret` | yes |
| ARM64 Mach-O `.o` | `--target arm64 --emit macho` | The same, for macOS | yes |
| Wasm32 `.wasm` | `--emit wasm` | Module bytes, encoding determinism, bounds guards, CFG-TV, `bounded(fuel)`, `volatile`, `secret` | yes |
| NVIDIA `.ptx` | `--emit ptx` | PTX text, bounds, termination, barriers, scoped race checks, CFG-TV | yes |
| Vulkan SPIR-V `.spv` | `--emit spv` | SPIR-V binary: bounds, termination, barriers, global WW/RW & shared-epoch races | no |
| Metal `.metal`, WebGPU `.wgsl` | `--emit metal`, `--emit wgsl` | Shader text: bounds, termination, barriers, global WW/RW & shared-epoch races | no |

[`Core/CfgTv`](../../../lean/MallowCert/Core/CfgTv.lean) compares scalar control flow and supported scalar IEEE-754 operations with IR on x86-64, ARM64, Wasm32 and PTX. On x86-64 and ARM64 it also compares supported integer SIMD operations. Use `--tv-report` to see which procedures were compared.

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
- Only x86-64 supports `--emit-cert` and `verify --cert`. All three CPU and Wasm targets support `--hermetic`, `export-lean`, `bounded(fuel)`, `volatile` and `secret`.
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

- exactly one `gpu proc` with storage buffers followed by up to 32 `u32` or `f32` scalar parameters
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

Output is limited to 128 KiB. Prefer one source for all four formats, as in [`gpu_add.mlw`](../examples/gpu_add.mlw). All four share [`Core/RaceFree.lean`](../../../lean/MallowCert/Core/RaceFree.lean) for global write/write and read/write conflicts and shared memory between barriers.

SPIR-V, Metal and WGSL require static separation. PTX supports XOR swizzles and 2D quotient/remainder grids with sufficient stride and overflow bounds. Use `--require-ptx-race-static` on `check` or `build` to require coverage of all legal grids or all non-wrapping grids. Observe the reported grid limit or [check one exact launch](#check-one-exact-launch).

## What the host must do

The proof assumes a correct launch. Nothing on the GPU checks it, and a wrong length is undefined behavior.

1. Pass the true length of every buffer, in elements.
2. Keep writable buffers separate from every other buffer.
3. Meet each `requires` clause, for lengths and for scalars.
4. PTX: start every buffer on a 16-byte boundary. `check --assumptions` lists the ones that vec4 accesses depend on, as `requires_align16`.
5. PTX: load the exact text that was checked. It is PTX 8.5 for `sm_80`, so the GPU needs compute capability 8.0 or newer. A T4 refuses it.

In the table, `n` counts storage buffers. SPIR-V, Metal and WGSL share an optional [scalar block](../../../lean/MallowCert/Core/GpuScalar.lean). Field `i` starts at byte offset `4 * i`, counting from zero. Omit the binding for an empty block.

| Format | Arguments, in declaration order | Entry point |
| --- | --- | --- |
| PTX | For each buffer a `u64` address and a `u64` length, then the scalars. The compiler refuses a scalar declared before a buffer. | The proc's name, workgroup size fixed with `.reqntid` |
| SPIR-V | Set 0, buffers at bindings 0 to n-1, scalar uniform block at n. Lengths come from buffer sizes. | The proc's name, Vulkan 1.1 or newer |
| Metal | Buffers at 0 to n-1, then their lengths as `u32` constants at n to 2n-1, then the scalar constant block at 2n. Dispatch whole threadgroups. | The proc's name |
| WGSL | `@group(0)`, buffers at bindings 0 to n-1, scalar uniform block at n. Lengths come from `arrayLength`. | The proc's name |

For `count` elements, round the grid up to `groups = (count + 63) / 64` for `workgroup(64)`, and guard `global_id.x` in the kernel.

## Check one exact launch

Read `ptx-race:` before launching. A bounded result covers at most three workgroups. With `per-goal witness only`, each check may use a different launch. In either case, check the actual grid with this command.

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

`mallow pack --vendor` builds AVX-512, AVX2, baseline, ARM64 and scalar tiers into one library. It writes the bytes Lean accepted as `.S` files, plus a C dispatcher that checks the CPU. The [`pkg/`](../../../pkg/README.md) libraries cover byte addition, search, audio, blur, bloom, film grading and 2D painting with [`pkg/paint`](../../../pkg/paint/README.md). [`pkg/jit`](../../../pkg/jit/README.md) loads certified guests on x86-64 Linux.
