---
name: benchmax
description: Benchmax one hot loop in a Blood, C or Rust app with Mallow. Use when asked to optimize a hot loop with provably safe assembly, SIMD (AVX2, AVX-512 or ARM64 NEON), PTX or GPU offload and prove the whole app got faster.
---

# Benchmax

> Profile my app. Benchmax one hot loop in Mallow. Keep the fallback. Require `--deny-unsafe`, identical output and a faster app.

Keep the original active until all seven steps pass. On failure, undo only your optimization, save the evidence and say why. Don't push or publish.

## 1. Profile and freeze the contract

Find the project's real benchmark or ask for a representative command and input. Before editing, save the stock release binary, command, input hashes, output bytes, exit status and elapsed time. Freeze the workloads, comparison versions, settings and claims. Reserve a held-out corpus.

Profile that command (e.g. with Linux perf). Confirm one loop's share of wall time by timing the enclosing phase. **If I/O dominates or no loop matters, stop and report the profile.** Keep the original Blood, C or Rust loop callable at runtime with `MALLOW_<APP>=0`.

## 2. Pick the smallest target that fits

Read [Mallow](../mallow/SKILL.md) for syntax and ISA rules. Count dispatch, tails and copies.

| Work | Try |
| --- | --- |
| Short, irregular or branchy | Scalar, or SWAR for several independent bytes in one word. |
| Contiguous x86-64 data | [AVX2](../mallow/examples/simd_add.mlw) with a scalar tail. Guard `n >= W` before computing `n - W`. |
| Wide x86-64 batches | [AVX-512](../../examples/hello_add_bytes.mlw) with a prefix mask (`k1` here) for exactly the remaining lanes. Load with `{km} {z}`, store with `{km}`. |
| ARM64 | NEON for 16-byte chunks. Use `shl` and `sli` for lane shifts and inserts. For a single full vector use `ldr` (`ld1` isn't supported here). |
| Many parallel tiles already in VRAM | PTX. A single PCIe host-to-device copy can erase the win. Batch resident work. For shared memory, alternate disjoint halves by tile parity, write, call one uniform `barrier()`, then read. Reusing the same half needs a second barrier before overwrite. Check occupancy. |

### Diagnose the cost before choosing a rewrite

[Build `main`](../../README.md#build-from-source) for the [Lowering Checker](../../docs/verification.md#lowering-checker) and these post-v0.2.0 options. Compare reports before and after. The examples use the [interop kernel](../../examples/interop/kernel/add_bytes.mlw) as `kernel.mlw`.

```sh
mallow check --lowering-report --lowering-root-only kernel.mlw
mallow check --report-proc add_bytes --strict-lowering kernel.mlw
```

| Signal | Experiment |
| --- | --- |
| Loop spills (`W0801`) | Shorten live ranges. Try `pin lease` for the cursor, `no_spill` for the whole procedure. For a rare direct helper call, compare ordinary and private `cold proc` on native targets. Measure at the real slow-path frequency. |
| Loop checks (`W0802`) | Prove the bound before the loop and require `no_bounds_checks`. Only use `h: guarded_u32 mut slice<u64>` when the native host already protects the unused part of a 32 GiB arena. Include mapping costs and test faults in isolation. |
| Branch ladder (`W0803`) | Try `table match` for dense arms. For a threaded VM or parser, benchmark [table tail calls](../mallow/references/language.md#dispatch-through-a-procedure-table) with `table ops = [p0, p1];` and `return tailcall ops[idx else def](x);`. Use public indices and matching signatures. Include default cases and realistic opcode frequencies. |
| Tiny x86 leaf with `vzeroupper` (`W0804`) | Compare batching or inlining. Retain required transition instructions. |
| Widening just to check overflow | Test `lease (r, flag) = add_ovf(a, b);`, `sub_ovf` or `mul_ovf` on matching 32/64-bit words. For unsigned limbs chain `add_carry` or `sub_borrow` with a `bool` input. Compare both outputs at the limits. |
| Copying words to a byte buffer | Try native SIMD `[h.ptr + pb]` (`scale = 1`) on `slice<T>` or `mut slice<T>` for stores. Bound the full vector, then advance `pb += 32` for AVX2. Test every byte displacement. |

Warnings default on. `-Wno-lowering` silences them. Explicit contracts still fail in dependencies even with `--lowering-root-only`.

## 3. Change one call site

Keep the app, CLI and public API intact. Show the dispatcher, kernel, binding and build rule. Mark generated files separately. Build in a fresh directory and stop on any failed command. For ELF, certify and emit the C interface together. Require `--require-tv-all` for eligible x86-64, ARM64, Wasm32 and PTX kernels. Omit it only when the report explains why comparison is unsupported.

```sh
mallow fmt --check kernel.mlw
mallow lint kernel.mlw
mallow build --deny-unsafe --emit elf --tv-report --assumptions --c-header kernel.h --c-abi-asm kernel_abi.s --require-tv-all -o kernel.o kernel.mlw
mallow verify kernel.o --against kernel.mlw
```

Link exactly that object. Record its hash and check the link inputs, including any archive member. Copy the [interop build rules](../../examples/interop/README.md) for your host.

- **C** includes `kernel.h`, calls `mw_<name>` and links `kernel.o` and `kernel_abi.s` for the ABI fingerprints.
- **Blood** runs `ar rcs vendor/lib/libkernel.a kernel.o`, copies the generated FFI stanza into `package.blood` and wraps the extern service alongside the pure Blood implementation.
- **Rust** uses `build.rs` to create `libkernel.a` in `OUT_DIR`, adds that directory to the native link search path and calls the generated slice wrappers.

Generate only the binding you need from the same source.

```sh
mallow bindgen --blood --namespace app.kernels --service Kernels --lib kernel -o bindings.blood kernel.mlw
mallow bindgen --rust --lib kernel -o bindings.rs kernel.mlw
```

For PTX on `main`, load the checked text and [encode the actual launch](../mallow/references/targets.md#check-one-exact-launch) with grid size, addresses, element counts and scalar bits. Changing any of them requires a new check.

```sh
mallow check --assumptions gpu.mlw
mallow build --deny-unsafe --require-tv-all --emit ptx -o gpu.ptx gpu.mlw
mallow verify gpu.ptx --against gpu.mlw --launch grid.ptl1
```

## 4. Show the proof boundary

- Save stdout and stderr. Require Lean acceptance and `0 trust boundaries` from `--assumptions` for ordinary kernels. A [guarded arena](../../docs/verification.md#guarded-arenas-and-byte-offsets) adds an explicit host assumption. Verify it against the C header and actual mapping, or keep ordinary slices. `--hermetic` forbids it. Record `tv: compared N/M procs`, names and every skip reason.
- [Lean checks](../../docs/verification.md) memory safety and compares eligible code against IR, including native integer SIMD and supported scalar IEEE-754 operations. Test the algorithm, packed float SIMD and approximate GPU math independently. The host, linker and GPU driver remain trusted.
- At dispatch, check live allocations, true lengths **in elements**, writable slices disjoint from all others, alignment and every `requires`. Keep buffers alive through completion. Check all CPU features (x86 CPUID and OS vector state) or GPU capability and launch limits. PTX needs 16-byte buffer alignment. Fall back before the call if any precondition fails.

## 5. Fail publicly once

In a fresh temporary directory, copy the same kernel and remove `{km} {z}` from a masked tail load or change `i < n` to `i <= n`. Repeat the strict build. Save the mutation, bounds diagnostic, nonzero exit and evidence that **no object exists**. A stale object or unrelated failure fails this check. Never link after a failed build.

Also make an in-bounds wrong answer **in the source** (e.g. subtract instead of add). Require the changed source to certify and the output test to catch it. Changing only the object against the original addition IR would fail CFG-TV. Discard both mutations. Rebuild and verify the safe version.

## 6. Require zero bytes different

Compare stock, automatic dispatch and forced fallback (`MALLOW_<APP>=0`, or `MALLOW=0` for a global switch). Also disable the target feature and exercise automatic fallback. Trace the selected path separately from program output. Confirm the hot loop ran on the chosen target.

Check exit status, stdout, result files and returned bytes against stock. Include the real workload, held-out corpus, empty, rare, absent and dense matches, short reads and an unterminated last record. Test misaligned offsets and lengths `0, 1, 7, 8, 15, 16, 31, 32, 63, 64, 65` plus `W-1, W, W+1` for each vector width. Reject any drift.

### Optional: Pure `.wasm` Oracle & Universal Bit-Exact Proof

1. Copy the pure Rust, Blood or C loop into a closed scalar Wasm module. Keep the original fallback active while tuning and timing Mallow candidates. The [Rust recipe](../../examples/wasm_oracle_demo/build.sh) uses `rustc --crate-type cdylib --target wasm32-unknown-unknown -C opt-level=2 -C jump-tables=no ref.rs -o ref.wasm`.
2. On `main`, run `mallow import-wasm ref.wasm --export blend_ref --export html_classify_ref -o RefWasm.lean` and `mallow export-lean --target x86_64 --emit elf kernels.mlw -o OracleX86.lean`. Repeat the export for each eligible target.
3. Follow [Equiv.lean](../../examples/wasm_oracle_demo/Equiv.lean) to prove the exported trace matches the imported bytes for **all inputs**. Record assumptions and run the proof in Lean. Generating the files alone proves no equivalence.
4. For deterministic `f32`/`f64` physics, pin rounding, fusion, subnormal and NaN behavior. The [`f32` Euler proof](../../examples/deterministic_sim/README.md) covers x86-64, ARM64, Wasm32 and PTX. Keep the parity tests and timings.

## 7. Time the whole app

Warm up both builds. For each configuration run **at least 15 interleaved pairs** of unmodified stock and automatic dispatch, randomizing order within each pair. Time process start through exit, including startup, dispatch, transfers, synchronization and output. Match cores, workers, flags, cache policy and load. Keep every sample and failure. Report patched/off separately.

Repeat in a second clean session. For each workload and session report both medians and `median(stock) / median(candidate)`. Resample whole pairs with replacement at the original sample size 10,000 times with a recorded seed. Recompute the ratio each time. Take percentiles 2.5 and 97.5 for the paired 95% bootstrap CI. **Keep only if the lower bound exceeds 1.0× in both sessions for every claimed win.** On a tie or loss restore the original and report the losing rows.

### Benchmax Receipt

Fill from this run. Attach the replay script, full diff, logs and all rows.

```text
Kept/reverted because ___ | app + revision ___ | loop ___ (___% wall) → target ___
Diff ___ | generated ___ | actual paths ___ | binary/object hashes ___
Lean ___ | TV ___/___, skips ___ | assumptions ___ | host obligations ___
Broken tail ___ (exit ___, no object) | wrong answer caught ___
Parity ___ cases, ___ bytes different, exit status ___ | input hashes ___
Workload ___ | session ___ | ___ pairs | stock ___ ms → auto ___ ms | off ___ ms
Speedup ___× [___, ___] paired 95% CI | seed ___ | raw samples + errors ___
CPU/GPU, OS, load ___ | tool versions + flags ___ | replay command ___
```

From a clone, run [`bash skills/benchmax/check.sh`](check.sh) after changing this skill or the compiler. Set `MALLOW` to select the binary. The check uses Python 3 and `cc` for the native guard-page tests on x86-64 Linux and Apple Silicon macOS.
