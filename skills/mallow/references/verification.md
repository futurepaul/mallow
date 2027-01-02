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
| **Proved by Lean** about the artifact | Bounds, memory permissions and division safety. On x86-64, ARM64 and Wasm32, encoding determinism, stack and ABI rules. On all four GPU formats, termination, matching barriers and [race checks within the reported launch scope](#gpu-launches). |
| **Proved when it applies** | [CFG-TV and trace refinement](#return-values) on x86-64, ARM64, Wasm32 and PTX. On CPU and Wasm, termination with `bounded(fuel)`, `volatile` concurrent safety and architectural `secret` noninterference. |
| **Test independently** | Packed floating-point SIMD, approximate GPU math, and agreement with the intended algorithm unless covered by a separate specification proof. |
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

[`Core/CfgTv.lean`](../../../lean/MallowCert/Core/CfgTv.lean) checks compared procedures against the submitted IR by default.

- **x86-64, ARM64 and Wasm32** compare scalar control flow, bounds, addresses, calls, spills and return values across loops. An independent proof covers entry traps on violated export `requires` clauses.
- **PTX** (`PXT1`) compares each lane’s control flow, scalar values, addresses, store payloads and barriers. Some operations, including shuffles and tensor products, depend on supplied replies.
- **Numeric operations** include supported integer SIMD on x86-64 and ARM64 and scalar IEEE-754 on all four targets. Compare packed floating-point SIMD and approximate GPU operations such as `rcp` and `rsqrt` with a reference.

Read `tv: compared N/M procs` and use `--tv-report` to see skip reasons. Use `--require-tv <proc>` or `--require-tv-all` to reject skips. The [simulation theorem](../../../lean/MallowCert/Core/CfgTv.lean) is `cfgTv_simulation`.

To prove the algorithm, use `mallow export-lean` for x86-64 ELF, ARM64 ELF or Mach-O, Wasm32 or PTX. The generated `#guard` checks acceptance of the embedded artifact and witness. The machine theorem assumes acceptance. [Prove the trace meets your specification](../../../examples/lean_spec_demo/README.md#what-the-theorem-says) separately.

## Hermetic guests

`--hermetic` is for code you did not write. It implies `--deny-unsafe` and refuses writable globals, externs and I/O. `rodata` is allowed. Lean checks the x86-64 ELF, ARM64 ELF or Mach-O, or Wasm32 module for a closed set of calls and no writable static grants. The source gate also checks discarded declarations.

For Wasm32 `secret`, handle addresses and lengths stay public. All loaded data is private, even through aliases. Lean compares architectural trace prefixes for unmetered, frame-free leaves. Public branches and loops are allowed. Calls and unsupported instructions fail certification. The guarantee does not cover JIT optimizations or elapsed time.

`--hermetic` alone leaves execution time unbounded. For process isolation, [`pkg/jit`](../../../pkg/jit/README.md#the-filters) defaults to pre-mapped slots. Its `build_zero_exec_filter` denies new executable mappings, so a writable data descriptor cannot become executable code. Keep descriptors that can modify already executable memory out of the tab. The weaker `build_filter` requires closing **all** writable descriptors.

## Bounded execution

For `export bounded(fuel) proc`, Lean proves termination within the fuel step bound across non-recursive internal calls on x86-64 (`bounded_module_export_terminates`), ARM64 (`arm64_bounded_export_terminates`) and Wasm32 (`wasm_bounded_export_terminates`, `wasm_bounded_calls_acyclic`). The guarantee assumes a valid ABI entry. Without `bounded`, an endless loop can certify on any of these targets.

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

- **All four GPU formats (`PTX`, `SPIR-V`, `Metal`, `WGSL`)** share [`Core/RaceFree.lean`](../../../lean/MallowCert/Core/RaceFree.lean) for global write/write and read/write separation and shared memory between barriers. Respect the [reported launch scope](../../../docs/verification.md#write-and-read-write-races), coherent-read requirements and excluded atomics.
- `verify --launch grid.ptl1` settles one exact PTX launch of any grid size ([format](targets.md#check-one-exact-launch)).
- Not covered: unpartitioned indices loaded from memory (`out[ix[i]]`), and separate dispatches.

## Words to use

- Say **"Lean-certified memory safety"**, and name the target.
- Don't say "verified" about output values unless a Lean specification covers them. Say "tested against X at lengths Y".
- Don't say "race-free" about a GPU kernel without the launch it was proved for.
- Quote theorem counts only from [docs/verification.md](../../../docs/verification.md#counting-theorems).
