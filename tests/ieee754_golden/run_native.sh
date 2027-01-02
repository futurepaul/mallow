#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
arch=$(uname -m)
if [[ $arch == arm64 ]]; then
  mkdir -p ~/tmp
  folder=$(mktemp -d ~/tmp/mallow-ieee754.XXXXXXXX)
else
  folder=$(mktemp -d)
fi
trap 'rm -rf "$folder"' EXIT
flags=()
if [[ $arch == x86_64 ]]; then
  "${MALLOW:-../../target/mallow}" build --deny-unsafe ../scalar_float/scalar.mlw \
    --require-tv u32_f32 --require-tv u32_f64 --require-tv u64_f32 --require-tv u64_f64 \
    --c-header "$folder/kernel.h" --c-abi-asm "$folder/abi.s" -o "$folder/kernel.o" >&2
  flags=(-mfma -mavx512f -I"$folder" "$folder/kernel.o" "$folder/abi.s")
fi
"${BLOOD_CC:-clang}" -O2 -ffp-contract=off "${flags[@]}" -x c - -lm -o "$folder/native" <<< "$SOURCE"
"$folder/native"
