# A Rust Wasm module as a proof oracle

Write a pure function in Rust, Blood or C, compile it to a closed scalar
Wasm32 module, then use `mallow import-wasm` to bring those bytes into Lean.
Tune a Mallow kernel independently and use `mallow export-lean` to compare its
checked native trace with execution of the original Wasm.

Here [ref.rs](ref.rs) uses division and `matches!`. [kernels.mlw](kernels.mlw)
uses shifts and a 256-byte table. [Equiv.lean](Equiv.lean) checks the quoted
module against the embedded bytes by kernel reduction. It exhausts the 256
HTML bytes and proves the blend identity for all 16,777,216 byte triples by
bounding the intermediate product and relating division to the two shifts.

## Reproduce

Run from the repository root with the pinned Lean toolchain, Blood, Node and
Rust's `wasm32-unknown-unknown` target installed.

```sh
ulimit -c 0
export LEAN_NUM_THREADS=2 BLOOD_JOBS=2
(cd lean && bash build_static_lib.sh)
mkdir -p target
(cd compiler && blood build --release -o ../target/mallow)
examples/wasm_oracle_demo/build.sh
```

The script builds the Rust cdylib at optimization level 2 with jump tables
disabled so LLVM keeps the classifier as bit tests. It regenerates the four
Lean artifacts and compares the imported wrappers with Node/V8 on all HTML
bytes, 1,000 edge triples and 10,000 deterministic random triples. Rust
1.99.0 produced the checked-in module. Another compiler may emit different
instructions and require a new symbolic reduction. To recheck the committed
bytes with Lean alone, run `(cd lean && bash build_static_lib.sh --check-ratchet && lake build WasmImportAudit WasmOracleDemo)`.

For another module, use `target/mallow import-wasm ref.wasm --export f -m Ref -o Ref.lean`.
Repeat `--export` or omit it for every function. The default namespace is
`RefWasm`. The decoder accepts scalar MVP functions, direct calls, structured
control, numeric globals, a fixed memory and active data. It rejects imports,
start functions, indirect calls, growth, shared memory, SIMD, GC and exceptions.
Each call starts fresh and consumes fuel per instruction and frame exit.

## What the proof covers

`html_traces` and `blend_traces` establish equality unconditionally for the
quoted traces. `html_matches_rust_wasm` connects the result to x86-64 ELF
with the relocated table load answered by the authenticated byte.
`blend_matches_rust_wasm` connects it to x86-64 ELF, ARM64 ELF and ARM64
Mach-O. These machine theorems take the generated artifacts' acceptance
judgments as premises. Each generated module checks them with `#guard`.
The oracle is the exact Wasm binary. Rust compilation and agreement between
the Wasm model and V8 are outside the proof.
