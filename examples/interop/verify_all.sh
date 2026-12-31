#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
MALLOW="${MALLOW:-$(command -v mallow 2>/dev/null || echo "$HOME/.cache/mallow/mallow")}"
export MALLOW
export BLOOD_JOBS="${BLOOD_JOBS:-2}"

clean_all() {
    make -C "$ROOT/c" clean
    rm -rf "$ROOT/rust/target" "$ROOT/rust/Cargo.lock"
    "$ROOT/blood/build.sh" --clean
}

if [[ "${1:-}" == "--clean" ]]; then
    clean_all
    echo "Cleaned all build artifacts under $ROOT."
    exit 0
fi

if [[ ! -x "$MALLOW" ]]; then
    echo "error: mallow binary not found or not executable: $MALLOW" >&2
    exit 1
fi

KERNEL="$ROOT/kernel/add_bytes.mlw"

echo "=== [1/4] Kernel verification (offline Lean-4 in-process certification) ==="
"$MALLOW" fmt --check "$KERNEL"
"$MALLOW" lint --deny-warnings "$KERNEL"
env PATH="" MALLOW_CERT_BIN=/bin/false "$MALLOW" check --deny-unsafe --certify-inproc --assumptions "$KERNEL"
tmp_o="$(mktemp /tmp/mallow_interop_XXXXXX.o)"
trap 'rm -f "$tmp_o"' EXIT
env PATH="" MALLOW_CERT_BIN=/bin/false "$MALLOW" build --deny-unsafe --emit elf -o "$tmp_o" "$KERNEL"
rm -f "$tmp_o"

echo
echo "=== [2/4] C11 host integration (Makefile + PROT_NONE guard pages) ==="
make -C "$ROOT/c" clean test

echo
echo "=== [3/4] Rust host integration (Cargo build.rs + safe slice wrapper) ==="
(
    cd "$ROOT/rust"
    cargo test
    cargo run
)

echo
echo "=== [4/4] Blood host integration (bindgen --blood + check/lint/test/run) ==="
"$ROOT/blood/build.sh"

echo
echo "ALL INTEROP EXAMPLES PASSED (kernel + C11 + Rust + Blood)."
