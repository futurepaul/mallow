# Verification

The full ledger, with every theorem and limit, is [docs/verification.md](../../../docs/verification.md). This page is what you need while writing code.

- [How it works](#how-it-works) · [Proved, checked, assumed](#proved-checked-assumed) · [Which command proves it](#which-command-proves-it)
- [Return values](#return-values) · [Hermetic guests](#hermetic-guests) · [Bounded execution](#bounded-execution)
- [Checking files on disk](#checking-files-on-disk) · [GPU launches](#gpu-launches) · [Words to use](#words-to-use)

## How it works

1. The front end proves each access from your guards and `requires`. Failures are `E03xx` and point at your source.
2. The compiler picks registers and writes the artifact. It also writes a certificate: what each register holds at each step.
3. Lean's checker, built into `mallow`, decodes the finished bytes and checks them against the certificate and a policy taken from your source. Failures are `E0701`.
4. The file is written only if Lean accepts.

The certificate and the back end are not trusted. A codegen bug causes a rejected build, not an unsafe file.

## Proved, checked, assumed

| | |
| --- | --- |
| **Proved by Lean** about the artifact | Accesses in bounds, no writes to read-only memory, no division fault, stack and saved registers intact. On a GPU also termination and matching barriers. |
| **Proved when it applies** | Integer return values on x86-64, termination with `bounded(fuel)`, no write races on PTX |
| **Tested only** | SIMD, float and GPU results, which means every kernel you write for speed |
| **Assumed** | Callers pass valid, separate memory and true lengths. The CPU has the declared features. The front end understood your source. Lean's machine models match the hardware. |

`mallow check --assumptions f.mlw` lists what your file adds: `unsafe` procs, unresolved `extern proc`s, `par for` executors, and GPU buffers that need 16-byte alignment. **"none" does not cover a GPU launch.** It still has to [meet the contract](targets.md#what-the-host-must-do).

## Which command proves it

| Command | Lean runs? |
| --- | --- |
| `check` | **No.** Front end and laws only. |
| `check --certify-inproc` | Yes, the same verdict as `build`, with no file written |
| `build --emit elf`, `staticlib`, `macho`, `wasm`, `ptx`, `spv`, `metal`, `wgsl` | Yes, on the bytes it writes |
| `build --allow-unsafe` | On the safe procs only |
| `build --emit gas` | Yes, before your assembler takes over |
| `build --emit asm`, `doc-test`, `lint`, `diff-check` | No |

To show that no outside tool took part, run it with an empty `PATH`:

```sh
PATH="" MALLOW_CERT_BIN=/bin/false /path/to/mallow build --deny-unsafe f.mlw -o f.o
```

## Return values

On x86-64, `--emit elf` also proves that the machine code returns what the compiler's IR says, and that a broken `requires` traps ([`Tv.lean`](../../../lean/MallowCert/Tv.lean)).

- It covers integer and `bool` procs with no loops, buffer accesses, calls, SIMD or floats.
- Other procs are skipped **without a message**. Most real kernels are.
- For those, write a [`law … equiv`](language.md#laws) where the kernel is small, and a differential test everywhere.

## Hermetic guests

`--hermetic` is for code you did not write. It implies `--deny-unsafe` and refuses writable globals, externs and I/O. `rodata` is allowed. Lean's `hermetic_policy_sound` proves the ELF has no imports, and that its writes stay in its writable arguments and its own stack. x86-64 only.

It does not limit time. Add `bounded(fuel)` for that. To run such a guest in a sandboxed process, see [`pkg/jit`](../../../pkg/jit/README.md), and read its warning: **a tab that holds any writable file descriptor can get around that sandbox.**

## Bounded execution

For `export bounded(fuel) proc`, `bounded_export_terminates` proves that the export returns within `(fuel + 1) × instructions` steps, with no fault or trap, from any entry that respects the ABI. Without `bounded`, an endless loop certifies on every CPU target.

## Checking files on disk

```sh
mallow verify f.o --against f.mlw                         # rebuilds the certificate from source
mallow build --deny-unsafe --emit-cert f.cert f.mlw -o f.o
mallow verify f.o --against f.mlw --cert f.cert           # uses the saved one, x86-64 ELF only
```

- Any changed byte is rejected. The certificate is not trusted, and the policy always comes from the source.
- `verify --cert` proves the object. It does not repeat the source's laws and range checks. `check` does.
- It reads ELF, Mach-O, Wasm and PTX. It can't read `.a`, `.spv`, `.metal` or `.wgsl` files, or an object built with `--allow-unsafe`.

## GPU launches

- **PTX:** Lean compares non-atomic stores from different lanes. If the indices can't collide, the kernel is race-free for every legal launch of up to three workgroups. If they can, Lean only finds one launch that works, and yours may still race.
- `verify --launch grid.ptl1` settles it for [one exact launch](targets.md#check-one-exact-launch).
- Not covered: loads against stores, `shared` memory, indices loaded from memory, and separate dispatches.
- **SPIR-V, Metal and WGSL:** no race checks at all.

Ownership tables for `own<T>` and channels are proved in [`Protocol.lean`](../../../lean/MallowCert/Protocol.lean). Code that uses them [does not build yet](language.md#ownership).

## Words to use

- Say **"Lean-certified memory safety"**, and name the target.
- Don't say "verified" about output values unless a law or `Tv.lean` covers them. Say "tested against X at lengths Y".
- Don't say "race-free" about a GPU kernel without the launch it was proved for.
- Quote theorem counts only from [docs/verification.md](../../../docs/verification.md#counting-theorems).
