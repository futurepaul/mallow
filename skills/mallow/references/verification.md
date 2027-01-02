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
| **Proved by Lean** about the artifact | Accesses in bounds, no writes to read-only memory, no division fault, stack and saved registers intact, x86-64 encoding determinism (`encode_eq_imp_step_eq`). On all four GPU formats also termination, matching barriers, and static global WW/RW + shared-epoch race freedom. |
| **Proved when it applies** | IR-to-machine CFG correspondence across x86-64, ARM64 and Wasm32 (incl. scalar control/bounds/addresses inside SIMD procs on x86-64 & ARM64), compiled traces with `export-lean`, x86-64 return values & struct stores with `MWT2`, termination with `bounded(fuel)`, `volatile` concurrent safety, `secret` constant-time noninterference |
| **Tested only** | SIMD lane arithmetic, float arithmetic and GPU numeric results, which means every kernel you write for speed |
| **Assumed** | Callers pass valid, separate memory and true lengths. The CPU has the declared features. The front end understood your source. Lean's machine models match the hardware. |

`mallow check --assumptions f.mlw` lists what your file adds: `unsafe` procs, unresolved `extern proc`s, GPU buffers that need 16-byte alignment, and (with `--certify-inproc`) any `uncompared-tv:` procs skipped by CFG-TV. **"none" does not cover a GPU launch.** It still has to [meet the contract](targets.md#what-the-host-must-do).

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

All three CPU/Wasm targets (`x86-64`, `ARM64`, and `Wasm32`) run lockstep CFG-level IR-to-machine translation validation (`Core/CfgTv.lean`, `cfgTv_simulation`):

- It compares scalar control flow, bounds, memory addresses, calls, spills, globals, and return values across loops, calls, and slices — including scalar control flow, bounds, and addresses inside x86-64 and ARM64 SIMD procedures (vector payloads remain opaque).
- **No silent skipping:** every certified build prints `tv: compared N/M procs` with skip reasons. Use `--tv-report` to inspect every proc, or `--require-tv <proc>` / `--require-tv-all` to fail closed if a proc was not compared.
- On x86-64, `--emit elf` also runs `Tv.lean` (`MWT2`) for pure and struct-mutating integer, `bool`, `rodata` LUT, `mulhi`, and constant-loop procs, proving return values, struct stores, and exact `requires` trapping, and connects to external Lean 4 specs via `mallow export-lean` and `mallow diff-lean`.
- `export-lean` embeds the artifact and compares the quoted graph with the decoded witness on all three targets. Use `--target arm64`, `--emit macho` or `--emit wasm` to select another output. The generated `#guard` checks acceptance. The machine theorem takes that judgment as a premise.
- For SIMD and floating-point arithmetic, test the kernel against an independent scalar reference.

## Hermetic guests

`--hermetic` is for code you did not write. It implies `--deny-unsafe` and refuses writable globals, externs and I/O. `rodata` is allowed. Lean checks the x86-64 ELF, ARM64 ELF or Mach-O, or Wasm32 module for a closed set of calls and no writable static grants. The source gate also checks discarded declarations.

For Wasm32 `secret`, handle addresses and lengths stay public. All loaded data is private, even through aliases. Lean compares architectural trace prefixes for unmetered, frame-free leaves. Public branches and loops are allowed. Calls and unsupported instructions fail certification. The guarantee does not cover JIT optimizations or elapsed time.

It does not limit time. Add `bounded(fuel)` for that. To run such a guest in a sandboxed process, see [`pkg/jit`](../../../pkg/jit/README.md), and read its warning: **a tab that holds any writable file descriptor can get around that sandbox.**

## Bounded execution

For `export bounded(fuel) proc`, Lean proves that the export returns within its fuel step bound, with no fault or trap, from any entry that respects the ABI (`bounded_export_terminates` and cross-call `bounded_module_export_terminates` on x86-64; leaf `arm64_bounded_export_terminates` on ARM64; leaf `wasm_bounded_export_terminates` on Wasm32). Without `bounded`, an endless loop certifies on every CPU target.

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

- **All four GPU formats (`PTX`, `SPIR-V`, `Metal`, `WGSL`)** share [`Core/RaceFree.lean`](../../../lean/MallowCert/Core/RaceFree.lean) and prove global write-write, global read-write, and shared-memory barrier-epoch race freedom for static disjointness (including bit-partitioned and 2D tiled indices, and coherent immutable command reads on PTX).
- `verify --launch grid.ptl1` settles one exact PTX launch of any grid size ([format](targets.md#check-one-exact-launch)).
- Not covered: unpartitioned indices loaded from memory (`out[ix[i]]`), and separate dispatches.

## Words to use

- Say **"Lean-certified memory safety"**, and name the target.
- Don't say "verified" about output values unless a Lean specification covers them. Say "tested against X at lengths Y".
- Don't say "race-free" about a GPU kernel without the launch it was proved for.
- Quote theorem counts only from [docs/verification.md](../../../docs/verification.md#counting-theorems).
