#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")" && pwd)"
MALLOW_BIN="${MALLOW_BIN:-/home/futurepaul/.cache/mallow/mallow}"

if [[ ! -x "$MALLOW_BIN" ]]; then
  echo "error: Mallow compiler not found or not executable at $MALLOW_BIN" >&2
  exit 1
fi

mkdir -p "$ROOT_DIR/www"

echo "=== [1/4] Compiling Lean-verified x86-64 ELF64 objects (zero GAS, zero external certifier) ==="
PATH="" MALLOW_CERT_BIN=/bin/false "$MALLOW_BIN" build --deny-unsafe --emit elf \
  -o "$ROOT_DIR/kv_store.o" "$ROOT_DIR/kv_store.mlw"
PATH="" MALLOW_CERT_BIN=/bin/false "$MALLOW_BIN" build --deny-unsafe --emit elf \
  -o "$ROOT_DIR/server_core.o" "$ROOT_DIR/server_core.mlw"

echo "=== [2/4] Compiling Wasm32 3D raytracer (raytracer.mlw -> www/raytracer.wasm) ==="
"$MALLOW_BIN" build --target wasm32 --emit wasm \
  -o "$ROOT_DIR/www/raytracer.wasm" "$ROOT_DIR/raytracer.mlw"

echo "=== [3/4] Linking and stripping mallow-httpd ==="
cc -Os -Wall -Wextra -Werror \
  -o "$ROOT_DIR/mallow-httpd.unstripped" \
  "$ROOT_DIR/server_runner.c" "$ROOT_DIR/kv_store.o" "$ROOT_DIR/server_core.o"
strip -s -o "$ROOT_DIR/mallow-httpd" "$ROOT_DIR/mallow-httpd.unstripped"
chmod +x "$ROOT_DIR/mallow-httpd"
rm -f "$ROOT_DIR/mallow-httpd.unstripped"

echo "=== [4/4] Footprint summary ==="
size -A "$ROOT_DIR/kv_store.o" "$ROOT_DIR/server_core.o"
echo "  kv_store.o:           $(wc -c < "$ROOT_DIR/kv_store.o") bytes"
echo "  server_core.o:        $(wc -c < "$ROOT_DIR/server_core.o") bytes"
echo "  www/raytracer.wasm:   $(wc -c < "$ROOT_DIR/www/raytracer.wasm") bytes"
echo "  mallow-httpd (strip): $(wc -c < "$ROOT_DIR/mallow-httpd") bytes"
