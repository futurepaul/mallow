#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
export LEAN_NUM_THREADS=2 BLOOD_JOBS=2
cd "$(dirname "$0")"
demo=$PWD
mallow=${MALLOW:-"$demo/../../target/mallow"}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

rustc --version
# Keep matches! as branches and bit tests even on LLVM versions that would
# otherwise introduce a data segment containing a compiler-generated LUT.
rustc --crate-type cdylib --target wasm32-unknown-unknown -C opt-level=2 \
  -C jump-tables=no ref.rs -o "$tmp/ref.wasm"
"$mallow" import-wasm "$tmp/ref.wasm" --export blend_ref --export html_classify_ref -o RefWasm.lean
"$mallow" export-lean --target x86_64 --emit elf kernels.mlw -o OracleX86.lean
"$mallow" export-lean --target arm64 --emit elf kernels.mlw -o OracleArm64.lean
"$mallow" export-lean --target arm64 --emit macho kernels.mlw -o OracleMachO.lean
node vectors.mjs "$tmp/ref.wasm" > "$tmp/vectors"
cd ../../lean
lake build RefWasm
lake env lean --run "$demo/CrossCheck.lean" "$tmp/ref.wasm" "$tmp/vectors"
lake build WasmOracleDemo
