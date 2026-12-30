#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
bin=${1:-$root/target/mallow}
[[ $bin == /* ]] || bin="$PWD/$bin"
cd "$root"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"$bin" probe-mach
"$bin" doc-test README.md
for file in examples/*.mlw; do
    name=$(basename "$file" .mlw)
    "$bin" fmt --check "$file"
    PATH="" MALLOW_CERT_BIN=/bin/false "$bin" build --deny-unsafe --emit elf -o "$tmp/$name.o" "$file"
done
"$bin" check --deny-unsafe --certify-inproc examples
cc -O2 -Wall -Wextra -Werror tests/csrc/masked_guard_test.c \
    "$tmp/hello_add_bytes.o" "$tmp/vector_clipf.o" -o "$tmp/guard"
"$tmp/guard"

# A published package must match the checked example and its current ABI.
src=examples/hello_add_bytes.mlw
"$bin" build --deny-unsafe --emit gas -o "$tmp/add.s" "$src"
"$bin" bindgen --c "$src" -o "$tmp/mallow_bytes.h" --c-abi-asm "$tmp/abi.s"
"$bin" bindgen --blood --namespace mallow_bytes --service Bytes --lib mallow_bytes "$src" \
    | sed -n '1p; /^namespace /,$p' > "$tmp/bytes.blood"
cmp "$tmp/add.s" pkg/bytes/vendor/add.s
cmp "$tmp/abi.s" pkg/bytes/vendor/abi.s
cmp "$tmp/mallow_bytes.h" pkg/bytes/include/mallow_bytes.h
cmp "$tmp/bytes.blood" pkg/bytes/src/bytes.blood
