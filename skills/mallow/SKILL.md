---
name: mallow
description: Write, certify and ship Mallow kernels (safe structured assembly checked by Lean), or work on the Mallow compiler. Use when a task touches `.mlw` files, the `mallow` command, `mallow pack` or `bindgen` output, a hot loop that needs SIMD or a GPU kernel, or a Mallow `E0xxx` diagnostic.
---

# Mallow

Mallow is structured assembly. You pick the instructions and the control flow. Lean checks the finished machine code, and a rejected build writes no file.

- **Use it for** one hot loop with slices in and a number or a slice out. Keep the app in Blood, C or Rust.
- **Inner loop:** edit, run `mallow check --deny-unsafe --certify-inproc f.mlw`, then test against a plain reference.
- **Finish gate:** `mallow fmt --check`, `mallow lint`, `mallow build --deny-unsafe` for every target you ship, and your differential tests.
- **Check the algorithm separately.** Lean proves memory safety. For compared procedures, CFG-TV also checks supported native integer SIMD and scalar IEEE-754 operations against IR. Test packed floating-point SIMD and approximate GPU math against a reference. Use `export-lean` for an independent specification proof where supported. Always test at lengths 0, 1, W-1, W and W+1, where W is the vector width.
- **Working on the compiler or proofs?** Read [`AGENTS.md`](../../AGENTS.md) first.

## Write this

| Write | Not |
| --- | --- |
| `lease i: u64 = 0;` then `i += 1;` | `let mut i`, `lease mut i`, `i++` |
| `dst: mut slice<u8>, src: slice<u8>` | a pointer and a length, or `ptr` |
| `if i < s.len { … s[i] … }` | an index with no guard before it |
| `requires src.len >= dst.len`, one clause per line | `requires i + 32 <= src.len` (no arithmetic in contracts) |
| `if n >= 32 { lease last: u64 = n - 32; while i <= last { … } }` | `while i + 32 <= n`, which can wrap |
| `requires d > 0` before `x / d` | `requires d != 0` |
| `u64(x)`, `u8(x)` | `x as u64` |
| `select(c, a, b)`, `min(a, b)` | `c ? a : b` |
| `match x { 0 => { … } _ => { … } }` on `main` | An integer match without a default arm |
| `type Needle = distinct u8;` then `Needle(x)`, `n.raw()` | two plain `u8` parameters that can be swapped |
| `inline proc step(mut acc: v256, src: slice<u8>, i: u64)` | copied code |
| `match target { x86_64 => { … } _ => { … } }` | one file per CPU |
| `vzeroupper;` before a return or a call, after `v256` or `v512` | leaving the upper halves dirty |
| `unsafe proc` in its own small file | `unsafe { … }` blocks (not in this version) |

## A complete kernel

```rust mlw
target x86_64(+avx2);

// Adds src into dst, 32 bytes at a time.
export proc add_bytes(dst: mut slice<u8>, src: slice<u8>)
requires src.len >= dst.len
{
  lease i: u64 = 0;
  lease a: v256;
  if dst.len >= 32 {
    lease last: u64 = dst.len - 32;
    while i <= last {
      vmovdqu a, [dst.ptr + i];
      vpaddb a, a, [src.ptr + i];
      vmovdqu [dst.ptr + i], a;
      i += 32;
    }
  }
  while i < dst.len {
    dst[i] = dst[i] + src[i];
    i += 1;
  }
  vzeroupper;
}
```

A caller that breaks `requires` stops at a trap (`ud2`) before the body runs.

## Inspect a hot loop on main

[Build `main`](../../README.md#build-from-source) for these additions after v0.2.0. First run `mallow check --report-proc total f.mlw`. Look for `spills=0` and `bounds_elided=1/1`. Inspect `spilled` and `unelided` when present. Use `--lowering-report` for all procedures and `--lowering-root-only` to filter reports and warnings to roots. The example returns zero on overflow.

```rust mlw
target x86_64;

cold proc overflow() -> u64 {
  return 0;
}

export proc total(xs: slice<u64>) -> u64 no_spill no_bounds_checks {
  pin lease i: u64 = 0;
  lease acc: u64 = 0;
  while i < xs.len {
    lease (sum, full) = add_ovf(acc, xs[i]);
    if full {
      return overflow();
    }
    acc = sum;
    i += 1;
  }
  return acc;
}
```

[Lowering contracts](../../docs/verification.md#lowering-checker) reject a spill of one pinned value (`E0801`), any spill (`E0802`), a remaining runtime bounds check (`E0803`), or a `table match` fallback (`E0804`). Use at least four integer cases spanning at most 4,096 entries. This one is too small.

<!-- rejected: E0804 -->
```rust mlw
target x86_64;

export proc classify(x: u32) -> u32 {
  table match x {
    0 => {
      return 1;
    }
    _ => {
      return 0;
    }
  }
}
```

Default warnings flag loop spills (`W0801`), checks inside loops (`W0802`), branch ladders (`W0803`) and `vzeroupper` in small loop-free leaves (`W0804`). Use `--strict-lowering` in CI. `-Wno-lowering` suppresses warnings only.

- **Rare path.** A private, safe `cold proc` preserves extra native registers. It saves only those it can clobber and shares one epilogue across returns. Use direct calls only. Only the low 64 bits of preserved FP registers are guaranteed.
- **VM or parser.** Use [table tail calls](references/language.md#dispatch-through-a-procedure-table) across handlers. Declare `table ops = [p0, p1];` and `return tailcall ops[idx else def](x);` with a public unsigned index and matching signatures. Keep every edge in a cycle a table tail call.
- **Checked arithmetic.** On x86-64, ARM64 and Wasm32, `add_ovf`, `sub_ovf` and `mul_ovf` pair a wrapping word with a `bool` for matching 32/64-bit integers. Chain unsigned limbs with `lease (lo, carry) = add_carry(a, b, false);` and feed `carry` into the next limb. `sub_borrow` takes a borrow bit the same way.
- **Native arena.** Use `h: guarded_u32 mut slice<u64>` only for a host-reserved 32 GiB range with an inaccessible suffix. A `u32` lookup can fault there. Check `--assumptions` and the C header. Rust exposes only the raw `ffi` function. Blood bindgen rejects guarded exports. `--hermetic` rejects it.
- **Native SIMD.** `[h.ptr + pb]` takes a byte offset (`scale = 1`) into `slice<T>`, with `mut` for stores. For `u64` words use `pb = pc * 8 + d` or [advance by 32 bytes](../../tests/byte_simd/x86_64.mlw). Bound the full vector including displacement. `h.len` counts elements.

## Commands

```sh
mallow check --deny-unsafe f.mlw                          # front end only, instant
mallow check --deny-unsafe --certify-inproc f.mlw         # plus Lean: the same verdict as build
mallow check --deny-unsafe --certify-inproc --tv-report f.mlw   # list CFG-TV coverage per proc
mallow check --assumptions f.mlw                          # what you still have to trust
mallow fmt f.mlw && mallow lint f.mlw

mallow build --deny-unsafe --emit elf f.mlw -o f.o        # x86-64 or ARM64 object
mallow build --deny-unsafe --require-tv-all --emit elf f.mlw -o f.o  # fail if any proc skips CFG-TV
mallow build --deny-unsafe --emit staticlib f.mlw -o libf.a
mallow build --deny-unsafe --target arm64 --emit macho f.mlw -o f.o
mallow build --deny-unsafe --emit wasm f.mlw -o f.wasm
mallow build --deny-unsafe --emit ptx f.mlw -o f.ptx      # GPU: ptx, spv, metal or wgsl
mallow build --hermetic f.mlw -o f.o                      # x86-64, ARM64 or Wasm32 guest with no writable globals or host calls
mallow build --allow-unsafe f.mlw -o f.o                  # safe and unsafe procs together, unsafe ones listed
mallow build --timings f.mlw -o f.o                       # where the milliseconds went

mallow verify f.o --against f.mlw                         # check a file on disk again
mallow verify f.ptx --against f.mlw --launch grid.ptl1    # one exact GPU launch is free of write races
mallow export-lean f.mlw -o Impl.lean                     # embed an x86-64 ELF, ARM64 ELF/Mach-O, Wasm32 or PTX artifact in Lean
mallow import-wasm ref.wasm --export f -o RefWasm.lean     # use a closed scalar Wasm function as the proof oracle
mallow diff-lean f.mlw --proc f --lean Spec.f --lean-file Spec.lean  # test against Lean spec before proving

mallow bindgen --c f.mlw -o f.h --c-abi-asm f_abi.s       # also --rust and --blood
mallow pack --name NAME --out-dir DIR --scalar-ns NS --vendor --tier SPEC [...]
```

See `mallow --help` for output formats and launch options. For `pack`, copy a real call from any [`pkg/*/build_pack.sh`](../../pkg/README.md).

## Modifiers

| Write | Means |
| --- | --- |
| `export proc` | Has a C symbol. Its `requires` clauses trap when broken. |
| `proc` | Private. The compiler proves `requires` at every call. |
| `inline proc` | A typed macro: expands at the call, has no symbol, may take `const n: u32`, `mut acc: v256`, `[T; N]` / `mut [T; N]` arrays, and a trailing `body: block(...)` parameter. |
| `export bounded(fuel) proc` | Lean proves it halts. Costs one unit of the `fuel: u64` parameter per loop iteration or table tail call. Pass fuel unchanged to bounded handlers. Exhaustion returns 0 on x86-64, ARM64 and Wasm32. |
| `secret x: u64` | In an export, Lean checks that branches, memory addresses and integer division operands stay public. On Wasm32 use unmetered leaves without stack frames. Use `select` for secret conditions. |
| `gpu proc … workgroup(64)` | A GPU kernel. |
| `unsafe proc` | Raw instructions, not certified. Needs `--allow-unsafe`. |

Private procedures must be reachable from an export, GPU kernel or inline procedure (`E0208`). Calls in inactive `match target` and `comptime` branches count, as do all handlers and defaults of a reachable table dispatch.

## Examples

Each builds offline as it stands. The commands are in its first lines.

| File | Shows |
| --- | --- |
| [`simd_add.mlw`](examples/simd_add.mlw) | AVX2 loop, scalar tail, no bounds checks |
| [`cross_cpu.mlw`](examples/cross_cpu.mlw) | One source for x86-64, ARM64 and Wasm32 with `match target` |
| [`hermetic_fuel.mlw`](examples/hermetic_fuel.mlw) | An untrusted guest that must halt |
| [`gpu_add.mlw`](examples/gpu_add.mlw) | One kernel for PTX, SPIR-V, Metal and WGSL |
| [`syscall_edge.mlw`](examples/syscall_edge.mlw) | One syscall per `unsafe proc`, safe code around it |
| [`law_clamp.mlw`](examples/law_clamp.mlw) | A branchless rewrite proved equal to its reference |

## Traps

- **`check` is not `build`.** Without `--certify-inproc`, Lean has not looked. A target you didn't build is a target you didn't check.
- **`doc-test` only parses and lowers.** It does not prove bounds.
- **`u32 + u32` wraps at 32 bits**, even when the result goes into a `u64`. Widen first: `u64(a) + u64(b)`.
- **An uninitialised `lease x: u32;` is accepted** and holds whatever was in the register.
- **Endless loops certify** unless the proc is `bounded(fuel)`.
- **A missing `vzeroupper` at a return is not reported.** At a call it is (`E0324`).
- **GPU race checking covers all four formats** via shared `Core/RaceFree.lean` (global WW, global RW, and shared-memory barrier epochs). Data-dependent store addresses without static separation and separate dispatches stay outside the static proof.
- **GPU launches are trusted.** Nothing traps when a host passes a wrong length. See [the launch contract](references/targets.md#what-the-host-must-do).

## References

- [Language](references/language.md): types, statements, contracts, SIMD, GPU, laws
- [Targets](references/targets.md): the eight outputs, calling conventions, GPU launches, C, Rust and Blood
- [Verification](references/verification.md): what is proved, what is assumed, and which command proves it
- [Errors](references/errors.md): each diagnostic with its fix

After changing this skill or the compiler, run [`skills/mallow/check.sh`](check.sh). It compiles every example and snippet here.
