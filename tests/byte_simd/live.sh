#!/usr/bin/env bash
# Run natively on x86-64 Linux (AVX2), ARM64 Linux or Apple Silicon.
set -euo pipefail
ulimit -c 0
case $(uname -sm) in
    "Linux x86_64") arch=x86_64; format=elf ;;
    "Linux aarch64") arch=arm64; format=elf ;;
    "Darwin arm64") arch=arm64; format=macho ;;
    *) echo "unsupported native target" >&2; exit 2 ;;
esac

compiler=${1:-mallow}
src=$(dirname "$0")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for name in "$arch" "$arch-bounds" "$arch-spill" cold; do
    "$compiler" check --target "$arch" --deny-unsafe --certify-inproc --require-tv-all "$src/$name.mlw"
    "$compiler" build --target "$arch" --deny-unsafe --require-tv-all --emit "$format" \
        "$src/$name.mlw" -o "$tmp/$name.o"
done
"${CC:-cc}" -O2 -Wall "$src/live.c" "$tmp"/*.o -o "$tmp/live"
"$tmp/live"
