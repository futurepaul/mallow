#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

MALLOW="${MALLOW:-$(command -v mallow 2>/dev/null || echo "$HOME/.cache/mallow/mallow")}"
AR="${AR:-ar}"
KERNEL="../kernel/add_bytes.mlw"

if [[ "${1:-}" == "--clean" ]]; then
    rm -rf build vendor .blood
    exit 0
fi

mkdir -p build vendor/lib

# 1. Emit Lean-4-certified ELF64 object and pack into vendor/lib/libadd_bytes.a.
"$MALLOW" build --deny-unsafe --emit elf -o build/add_bytes.o "$KERNEL"
"$AR" rcs vendor/lib/libadd_bytes.a build/add_bytes.o

# 2. Generate Blood shareable extern service bindings from the same Mallow source.
"$MALLOW" bindgen --blood \
    --namespace interop_blood.kernels \
    --service AddBytesKernels \
    --lib add_bytes \
    -o src/bindings.blood \
    "$KERNEL"

if [[ "${1:-}" == "--gen-only" ]]; then
    exit 0
fi

# 3. Typecheck, lint, test, and run with Blood 0.0.26–0.0.30.
export BLOOD_JOBS="${BLOOD_JOBS:-2}"
blood check
blood lint
blood test
blood run
