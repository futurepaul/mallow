# Mallow Interop Examples (C11, Rust, Blood)

Drop a **Lean-4-certified Mallow kernel** directly into a C11, Rust, or Blood project with zero C shims and zero hidden build magic.

All three examples link the exact same baseline x86-64 kernel in [`kernel/add_bytes.mlw`](kernel/add_bytes.mlw) (`target x86_64;` — runs on every x86-64 CPU with zero `SIGILL`):

- `add_bytes(dst: mut slice<u8>, a: slice<u8>, b: slice<u8>)` — 4x-unrolled modulo-256 bytewise addition (mut slice write + two slice reads).
- `find_byte(data: slice<u8>, needle: u8) -> u64 ensures ret <= data.len` — byte scan returning the first index or `data.len` if absent (slice read + proven postcondition).

Offline verification gate (zero network, zero external Lean subprocess):

```sh
mallow fmt --check kernel/add_bytes.mlw
PATH="" MALLOW_CERT_BIN=/bin/false "$(command -v mallow)" check --deny-unsafe --certify-inproc --assumptions kernel/add_bytes.mlw
# LEAN CERTIFIED OK (2 safe proc(s), 0 unsafe skipped): kernel/add_bytes.mlw
# tv: compared 2/2 procs
# ok: workspace (1 module(s), procs=2, bounds elided=16/16, max stack=0B)
# assumptions: none (0 trust boundaries)
```

## Side-by-Side Comparison

| Dimension | C11 (`c/`) | Rust (`rust/`) | Blood (`blood/`) |
| --- | --- | --- | --- |
| **Kernel build step** | `mallow build --deny-unsafe --emit elf -o build/add_bytes.o` (via `Makefile`) | `build.rs` runs `mallow build --deny-unsafe --emit elf` + `ar rcs libadd_bytes.a` | `build.sh` runs `mallow build --deny-unsafe --emit elf` + `ar rcs vendor/lib/libadd_bytes.a` |
| **Binding generation** | `mallow bindgen --c ../kernel/add_bytes.mlw -o build/add_bytes.h --c-abi-asm build/add_bytes_abi.s` | Hand-written `unsafe extern "C"` in `src/lib.rs` wrapped in safe `&[u8]` / `&mut [u8]` API | `mallow bindgen --blood --namespace interop_blood.kernels --service AddBytesKernels --lib add_bytes -o src/bindings.blood` |
| **ABI drift guard** | Link-time `__mw_abi_*` rodata references enforced automatically by `add_bytes.h` | Manual signature check (matches flattened `(ptr, len)` SysV64 ABI) | `mw_abi_fingerprint_*()` helpers + optional GNU ld `--require-defined=__mw_abi_*` |
| **Safety boundary** | Caller guarantees valid `(ptr, len)` slices and non-overlapping `dst`; Lean proves the machine code stays in `[ptr, ptr + len)` | Rust borrow checker guarantees slice validity and non-aliasing + wrapper checks equal lengths; Lean proves machine-code bounds safety | Blood slice bounds + `shareable extern service` effect boundary (with pure-Blood `ByteKernels.Scalar` fallback); Lean proves machine-code bounds safety |
| **Verify & run** | `make -C c test` | `(cd rust && cargo test && cargo run)` | `BLOOD_JOBS=2 ./blood/build.sh` |

## Run Everything

```sh
./verify_all.sh          # Verify kernel offline + build, test, and run C, Rust, and Blood
./verify_all.sh --clean  # Remove all build artifacts (build/, target/, vendor/, Cargo.lock, .o, .a)
```

Set `MALLOW=/path/to/mallow` to override binary discovery (defaults to `mallow` on `PATH`, falling back to `~/.cache/mallow/mallow`).

## Per-Language Notes

### C11 ([`c/`](c/))
- [`c/Makefile`](c/Makefile) compiles `kernel/add_bytes.mlw` directly to a Lean-verified ELF64 `build/add_bytes.o`, generates `build/add_bytes.h` and `build/add_bytes_abi.s`, and links with `cc -std=c11 -O2 -Wall -Wextra -Werror`.
- [`c/main.c`](c/main.c) verifies `mw_add_bytes` and `mw_find_byte` across lengths `0, 1, 7, 15, 16, 31, 32, 63, 64, 65, 257`, mismatched-length safety, and leading/trailing `PROT_NONE` guard pages flush against every slice boundary.

### Rust ([`rust/`](rust/))
- [`rust/build.rs`](rust/build.rs) invokes `mallow build --deny-unsafe --emit elf` into `OUT_DIR`, packs `libadd_bytes.a` with `ar rcs`, and emits `cargo:rustc-link-lib=static=add_bytes` plus `cargo:rerun-if-changed`.
- [`rust/src/lib.rs`](rust/src/lib.rs) exposes a 100% safe API (`add_bytes(&mut [u8], &[u8], &[u8])` and `find_byte(&[u8], u8) -> Option<usize>`) with unit tests; [`rust/src/main.rs`](rust/src/main.rs) runs a smoke demo.

### Blood ([`blood/`](blood/))
- [`blood/build.sh`](blood/build.sh) compiles `kernel/add_bytes.mlw` to `vendor/lib/libadd_bytes.a`, regenerates [`blood/src/bindings.blood`](blood/src/bindings.blood) with `mallow bindgen --blood`, and runs `blood check`, `blood lint`, `blood test`, and `blood run`.
- [`blood/src/service.blood`](blood/src/service.blood) wraps the generated `shareable extern service AddBytesKernels` behind an open `ByteKernels` service with both `ByteKernels.Native` and a zero-FFI pure-Blood `ByteKernels.Scalar` fallback.
- [`blood/src/interop_tests.blood`](blood/src/interop_tests.blood) checks bit-for-bit `Native == Scalar` parity across all 11 lengths, mismatched-length safety, ABI fingerprints, and concurrent `scope { fork { ... } }` execution.
