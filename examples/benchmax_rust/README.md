# Drop-In Rust Benchmax Example (`examples/benchmax_rust`)

**Keep your Rust app and pure-Rust fallback. Hand one hot loop to Lean-4-certified Mallow SIMD.**

This self-contained, zero-dependency Cargo crate demonstrates the full Mallow workflow in Rust on both **Linux x86-64** (AVX-512 & AVX2) and **Apple Silicon / ARM64** (NEON):

- **Keep your pure-Rust reference:** [`scan_csv_rust`](src/lib.rs) stays right beside the SIMD wrapper and runs automatically when `MALLOW_BENCHMAX=0` is set or a CPU lacks the required SIMD tier.
- **Certify automatically at build time:** [`build.rs`](build.rs) runs `mallow build --deny-unsafe --require-tv-all --emit elf|macho` and re-checks the emitted object bytes on disk with `mallow verify` before linking `libcsv_scan.a`.
- **Confine `unsafe` to one call:** [`src/lib.rs`](src/lib.rs) contains a single `unsafe extern "C"` declaration and a single `unsafe` call site, backed by a Lean-4-proved object (`0` trust boundaries, `100%` bounds elided, `0 B` stack, `1/1` CFG-TV compared).
- **Fail publicly once:** [`kernels/broken_overread.mlw`](kernels/broken_overread.mlw) drops `{km} {z}` from the AVX-512 tail load; Mallow rejects it with `E0341` before emitting any `.o` file.
- **Win cleanly with zero bytes different:** **12×–16× faster** than `rustc --release -C target-cpu=native` on Linux x86-64 (**~51 GB/s** vs **~3.2 GB/s**) and **16×–18× faster** on Apple M4 Pro (**~19 GB/s** vs **~1.1 GB/s**), with **0 bytes different** across every edge length (`0, 1, 7, 15, 16, 31, 32, 63, 64, 65, 127, 128, 129, 4096, 1_000_000`) and 500 fuzz inputs.

## Quickstart

Install `mallow` (or point `MALLOW=/path/to/mallow` to a local build), then run from `examples/benchmax_rust/`:

```sh
# 1. Build + Lean-certify + run all parity, fuzz, E0341 refusal, and cross-target cert tests
RUSTFLAGS="-C target-cpu=native" cargo test --release

# 2. Run paired, interleaved A/B benchmark (pure Rust vs Mallow SIMD) with 95% bootstrap CI
RUSTFLAGS="-C target-cpu=native" cargo run --release -- --bench

# 3. Exercise the pure-Rust fallback without recompiling
MALLOW_BENCHMAX=0 RUSTFLAGS="-C target-cpu=native" cargo run --release
```

On x86-64 Linux, `build.rs` selects [`kernels/csv_scan_avx512.mlw`](kernels/csv_scan_avx512.mlw) when `RUSTFLAGS` enables AVX-512 (`+avx512f, +avx512bw, +avx2, +bmi2, +pclmulqdq`, e.g. `-C target-cpu=native` on Zen 4/5 or AVX-512 Intel CPUs) and otherwise builds [`kernels/csv_scan_avx2.mlw`](kernels/csv_scan_avx2.mlw). Override with `MALLOW_KERNEL=avx2` or `MALLOW_KERNEL=avx512`. On Apple Silicon (`aarch64-apple-darwin`) and ARM64 Linux (`aarch64-unknown-linux-gnu`), `build.rs` builds [`kernels/csv_scan_arm64.mlw`](kernels/csv_scan_arm64.mlw) as Mach-O or ELF64 automatically.

## The Hot Loop: RFC 4180 CSV Quote-Aware Structural Scanner

Given an arbitrary CSV byte slice `input: &[u8]` and a bitmask slice `out_bits: &mut [u64]` (`ceil(input.len() / 64)` words), `csv_scan_structural` sets bit `i % 64` of `out_bits[i / 64]` if and only if `input[i]` is an **unquoted** field delimiter (`','`) or record delimiter (`'\n'`), respecting RFC 4180 `"..."` quotes (including doubled `""` escapes and quotes straddling 64-byte boundaries), and returns the total number of structural bytes found.

In idiomatic safe Rust (`scan_csv_rust`):

```rust
let mut in_quote = false;
let mut total = 0u64;
for (word, chunk) in out_bits[..needed].iter_mut().zip(input.chunks(64)) {
    let mut bits = 0u64;
    for (bit_idx, &b) in chunk.iter().enumerate() {
        if b == b'"' {
            in_quote = !in_quote;
        } else if !in_quote && (b == b',' || b == b'\n') {
            bits |= 1u64 << bit_idx;
            total += 1;
        }
    }
    *word = bits;
}
```

Because `in_quote` is a byte-by-byte loop-carried recurrence, even `rustc 1.99.0 --release -C target-cpu=native` cannot synthesize a SIMD prefix-XOR from it.

Each Mallow kernel replaces that loop with 64-byte data-parallel classification + prefix-XOR:

- **x86-64 AVX-512 ([`kernels/csv_scan_avx512.mlw`](kernels/csv_scan_avx512.mlw)):** 64-byte `vmovdqu8` loads + `vpcmpeqb` + `vpmovmskb` + 1-instruction `vpclmulqdq` carryless-multiply prefix-XOR + hardware-masked `{km} {z}` tail load (`0` over-reads, no scalar tail needed).
- **x86-64 AVX2 ([`kernels/csv_scan_avx2.mlw`](kernels/csv_scan_avx2.mlw)):** 2×32-byte `vmovdqu` loads + `vpcmpeqb` + `vpmovmskb` + `vpclmulqdq` prefix-XOR + safe scalar tail (`0..63` bytes).
- **ARM64 NEON ([`kernels/csv_scan_arm64.mlw`](kernels/csv_scan_arm64.mlw)):** 4×16-byte `ldr` loads + `uabd`/`umin`/`cmhi` classification + `uzp1`/`uzp2`/`orr` pairwise 64-bit movemask + 6-op branchless prefix-XOR + safe scalar tail (`0..127` bytes). Runs on baseline ARMv8.0 NEON (no optional crypto extensions).

## Proof Boundary & Certification

| Kernel | Target / Format | Object Size | Bounds Elided | Max Stack | Trust Boundaries | CFG-TV | `mallow verify` |
| --- | --- | ---: | :---: | ---: | :---: | :---: | :---: |
| [`csv_scan_avx512.mlw`](kernels/csv_scan_avx512.mlw) | `x86_64` ELF64 | 1,390 B | `4/4` (100%) | `0 B` | `0` | `1/1` procs | `LEAN VERIFIED` |
| [`csv_scan_avx2.mlw`](kernels/csv_scan_avx2.mlw) | `x86_64` ELF64 | 1,350 B | `5/5` (100%) | `0 B` | `0` | `1/1` procs | `LEAN VERIFIED` |
| [`csv_scan_arm64.mlw`](kernels/csv_scan_arm64.mlw) | `arm64` Mach-O | 1,618 B | `15/15` (100%) | `0 B` | `0` | `1/1` procs | `LEAN VERIFIED` |
| [`csv_scan_arm64.mlw`](kernels/csv_scan_arm64.mlw) | `arm64` ELF64 | 2,157 B | `15/15` (100%) | `0 B` | `0` | `1/1` procs | `LEAN VERIFIED` |

What each layer proves or checks:
- **Rust (`src/lib.rs`)**: borrow checker guarantees live, aligned, non-aliasing slices; wrapper checks `out_bits.len() >= words_for_len(input.len())` and runtime CPU features (`is_x86_feature_detected!`) before crossing FFI.
- **Lean 4 (inside `mallow`)**: proves the emitted `.o` bytes never read outside `[src_ptr, src_ptr + src_len)` or write outside `[out_ptr, out_ptr + out_len * 8)`, preserve ABI registers/stack, enforce `ensures ret <= src.len`, and match both IR scalar control flow/addresses and emitted integer SIMD lane operations (`vpcmpeqb`, `vpmovmskb`, `vpclmulqdq`, NEON `uabd`/`umin`/`cmhi`/`orr`, etc.) via CFG-TV.
- **Differential tests (`cargo test --release`)**: verify `0` bits different between `scan_csv` and `scan_csv_rust` across all edge lengths, misaligned subslices, quote-boundary corner cases, untouched sentinel words, and 500 fuzz trials. (CFG-TV proves the emitted SIMD binary matches its `.mlw` IR; differential tests check that the SIMD prefix-XOR algorithm matches `scan_csv_rust`.)
- **Still trusted**: the Rust host, linker, Mallow front end, and CPU hardware.

## Optional: Upgrade to an All-Inputs Proof via `.wasm` (`mallow import-wasm`)

You never have to install or write Lean to use Mallow. If you *do* want a mathematical proof that a hand-tuned Mallow binary matches your original Rust function for **every possible input** (no sampling, and no hand-transcribing a spec into Lean):

1. Compile the pure Rust function to WebAssembly (`rustc --crate-type cdylib --target wasm32-unknown-unknown -O`).
2. Import the compiled `.wasm` binary directly as your Lean oracle:
   ```sh
   mallow import-wasm ref.wasm --export my_func -o RefWasm.lean
   ```
3. Export your compiled Mallow binaries (`mallow export-lean ... -o Impl.lean`) and prove in Lean that the emitted x86-64 / ARM64 machine traces equal `RefWasm`.

See [`examples/wasm_oracle_demo/`](../wasm_oracle_demo/README.md) for a complete zero-`sorry` worked proof compiling pure Rust with `rustc` to a 464-byte `.wasm` and proving Mallow x86-64 ELF, ARM64 ELF, and ARM64 Mach-O binaries bit-exact to it across all 16,777,216 inputs. (This CSV scanner uses differential tests for its 64-byte slice SIMD loop; `import-wasm` currently covers closed scalar Wasm32 functions.)

## Fail Publicly Once (`E0341`)

[`kernels/broken_overread.mlw`](kernels/broken_overread.mlw) is identical to [`kernels/csv_scan_avx512.mlw`](kernels/csv_scan_avx512.mlw) except for one line in the `1..63`-byte tail:

```diff
-      vmovdqu8 z0 {km} {z}, [src.ptr + i];
+      vmovdqu8 z0, [src.ptr + i];
```

On a 65-byte input, that unmasked tail load would read 1 valid byte and **63 bytes past the end of the allocation**. Mallow refuses it before Lean runs and writes no object file:

```sh
mallow build --deny-unsafe --emit elf kernels/broken_overread.mlw -o /tmp/broken_overread.o
```

```text
error[E0341]: cannot prove 64-byte SIMD slice access is within bounds
  --> examples/benchmax_rust/kernels/broken_overread.mlw:108:7
     |
 108 |       vmovdqu8 z0, [src.ptr + i];
     |       ^
```

`cargo test --release` runs this negative test automatically (`broken_overread_refused_with_e0341`) and asserts nonzero exit status, `E0341`, and that no `.o` file exists on disk.

## Measured Results

All runs use 31 paired, interleaved rounds with deterministic randomized A/B order per round, 10,000 paired bootstrap resamples (`seed=0x5EEDBEEFCAFE2026`), and realistic RFC 4180 CSV data (`generate_csv_corpus`: quoted fields, embedded commas, escaped `""`, and multiline quoted values). Every run verified **0 bytes different** before timing.

### Linux x86-64 — AMD Ryzen 9 9950X3D

- **Host:** AMD Ryzen 9 9950X3D (Linux 7.3.6-15-omarchy, load average ~2.85–3.26)
- **Tools:** `rustc 1.99.0 (b940084d7 2026-09-28)`, `mallow 0.1.0`, `RUSTFLAGS="-C target-cpu=native"`
- **Replay:** `RUSTFLAGS="-C target-cpu=native" cargo run --release -- --bench`

| Tier / Session | Buffer | Pure Rust (median) | Mallow SIMD (median) | Speedup (95% paired CI) | Pair Wins | Diff |
| --- | ---: | ---: | ---: | ---: | :---: | :---: |
| AVX-512 (Session 1) | 1 MiB | 0.309 ms (3.39 GB/s) | **0.020 ms (51.78 GB/s)** | **15.27×** [15.16×, 15.47×] | 31/31 | 0 B |
| AVX-512 (Session 1) | 4 MiB | 1.276 ms (3.29 GB/s) | **0.082 ms (51.31 GB/s)** | **15.61×** [15.38×, 15.80×] | 31/31 | 0 B |
| AVX-512 (Session 1) | 16 MiB | 5.183 ms (3.24 GB/s) | **0.432 ms (38.80 GB/s)** | **11.99×** [11.70×, 12.59×] | 31/31 | 0 B |
| AVX-512 (Session 2) | 1 MiB | 0.326 ms (3.22 GB/s) | **0.022 ms (48.34 GB/s)** | **15.02×** [14.93×, 15.10×] | 31/31 | 0 B |
| AVX-512 (Session 2) | 4 MiB | 1.274 ms (3.29 GB/s) | **0.081 ms (51.74 GB/s)** | **15.72×** [15.61×, 15.94×] | 31/31 | 0 B |
| AVX-512 (Session 2) | 16 MiB | 5.178 ms (3.24 GB/s) | **0.413 ms (40.65 GB/s)** | **12.54×** [11.60×, 13.63×] | 31/31 | 0 B |
| AVX2 (`MALLOW_KERNEL=avx2`) | 1 MiB | 0.326 ms (3.21 GB/s) | **0.020 ms (52.17 GB/s)** | **16.23×** [16.02×, 16.29×] | 31/31 | 0 B |
| AVX2 (`MALLOW_KERNEL=avx2`) | 4 MiB | 1.268 ms (3.31 GB/s) | **0.078 ms (53.88 GB/s)** | **16.28×** [16.12×, 16.44×] | 31/31 | 0 B |
| AVX2 (`MALLOW_KERNEL=avx2`) | 16 MiB | 5.126 ms (3.27 GB/s) | **0.417 ms (40.23 GB/s)** | **12.29×** [11.84×, 13.15×] | 31/31 | 0 B |

*(Note: on Zen 5, AVX2 and AVX-512 reach nearly identical peak throughput at 64 bytes/iter because the AVX-512 kernel splits each 64-byte load via `vextracti64x4` into two 256-bit `vpcmpeqb`/`vpmovmskb` pipelines; AVX-512 additionally eliminates the scalar tail via hardware `{km} {z}` masking, while AVX2 runs on non-AVX-512 x86-64 hosts.)*

### macOS ARM64 — Apple M4 Pro

- **Host:** Apple M4 Pro (Darwin 25.6.0 arm64), `rustc 1.98.0 (88d9e12ae 2026-08-18)` with `-C opt-level=3 -C target-cpu=native`, linked against the Lean-verified `arm64` Mach-O object emitted from [`kernels/csv_scan_arm64.mlw`](kernels/csv_scan_arm64.mlw).

| Session | Buffer | Pure Rust (median) | Mallow NEON (median) | Speedup (95% paired CI) | Pair Wins | Diff |
| --- | ---: | ---: | ---: | ---: | :---: | :---: |
| Session 1 | 1 MiB | 1.335 ms (0.79 GB/s) | **0.080 ms (13.03 GB/s)** | **16.59×** [15.76×, 19.07×] | 31/31 | 0 B |
| Session 1 | 4 MiB | 3.733 ms (1.12 GB/s) | **0.230 ms (18.24 GB/s)** | **16.23×** [15.93×, 16.52×] | 31/31 | 0 B |
| Session 1 | 16 MiB | 14.724 ms (1.14 GB/s) | **0.874 ms (19.18 GB/s)** | **16.84×** [16.74×, 16.94×] | 31/31 | 0 B |
| Session 2 | 1 MiB | 1.340 ms (0.78 GB/s) | **0.075 ms (14.03 GB/s)** | **17.92×** [14.56×, 20.40×] | 31/31 | 0 B |
| Session 2 | 4 MiB | 3.676 ms (1.14 GB/s) | **0.222 ms (18.92 GB/s)** | **16.58×** [16.06×, 16.72×] | 31/31 | 0 B |
| Session 2 | 16 MiB | 14.642 ms (1.15 GB/s) | **0.867 ms (19.35 GB/s)** | **16.89×** [16.75×, 17.03×] | 31/31 | 0 B |

## Directory Layout

```text
examples/benchmax_rust/
├── Cargo.toml                  # Zero external dependencies
├── build.rs                    # Runs `mallow build --deny-unsafe --require-tv-all` + `mallow verify` + `ar rcs`
├── README.md
├── kernels/
│   ├── csv_scan_avx512.mlw     # x86-64 AVX-512F/BW + PCLMULQDQ (64 B/iter + masked tail)
│   ├── csv_scan_avx2.mlw       # x86-64 AVX2 + BMI2 + PCLMULQDQ (64 B/iter + scalar tail)
│   ├── csv_scan_arm64.mlw      # ARM64 NEON (64 B/iter + scalar tail; ELF64 & Mach-O)
│   └── broken_overread.mlw     # 1-line unmasked tail mutation refused by Mallow with E0341
└── src/
    ├── lib.rs                  # Pure-Rust reference + 1 `unsafe extern "C"` wrapper + parity/cert/E0341 tests
    └── main.rs                 # Parity runner & paired interleaved benchmark with 95% bootstrap CI
```
