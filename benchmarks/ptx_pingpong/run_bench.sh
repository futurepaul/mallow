#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
MALLOW="${MALLOW:-mallow}"
CC="${CC:-gcc}"
PAIRS="${PAIRS:-31}"
WARMUP="${WARMUP:-6}"
BLOCKS="${BLOCKS:-262144}"
CPU_BLOCKS="${CPU_BLOCKS:-16384}"
SEED="${SEED:-0x50707120270101}"

TMP_DIR="$(mktemp -d -t mallow-ptx-pingpong.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

PTX_2B="$TMP_DIR/tile_2barrier.ptx"
PTX_UNSAFE="$TMP_DIR/tile_1barrier_unsafe.ptx"
PTX_1P="$TMP_DIR/tile_1barrier_pingpong.ptx"
BIN="$TMP_DIR/bench_pingpong"

echo "=== Step 1: Lean-Verified PTX Compilation (--deny-unsafe --emit ptx) ==="

echo "[1/3] Compiling tile_2barrier.mlw (expect PASS)..."
"$MALLOW" build --deny-unsafe --emit ptx -o "$PTX_2B" "$SCRIPT_DIR/tile_2barrier.mlw"
if [[ ! -s "$PTX_2B" ]]; then
  echo "FATAL: tile_2barrier.mlw did not emit PTX" >&2
  exit 1
fi
BAR_2B="$(grep -c 'bar\.sync' "$PTX_2B" || true)"
echo "  -> PASS (bar.sync count in PTX: $BAR_2B)"

echo "[2/3] Compiling tile_1barrier_unsafe.mlw (expect REJECT with E0701 and NO .ptx)..."
set +e
UNSAFE_OUT="$("$MALLOW" build --deny-unsafe --emit ptx -o "$PTX_UNSAFE" "$SCRIPT_DIR/tile_1barrier_unsafe.mlw" 2>&1)"
UNSAFE_RC=$?
set -e
echo "  -> compiler output: $UNSAFE_OUT"
if [[ "$UNSAFE_RC" -eq 0 ]]; then
  echo "FATAL: tile_1barrier_unsafe.mlw unexpectedly succeeded!" >&2
  exit 1
fi
if [[ "$UNSAFE_OUT" != *"E0701"* ]] || [[ "$UNSAFE_OUT" != *"write race"* ]]; then
  echo "FATAL: tile_1barrier_unsafe.mlw did not fail with E0701 write race!" >&2
  exit 1
fi
if [[ -e "$PTX_UNSAFE" ]]; then
  echo "FATAL: tile_1barrier_unsafe.mlw emitted a .ptx file despite rejection!" >&2
  exit 1
fi
echo "  -> REJECTED as required (exit=$UNSAFE_RC, E0701 write race, 0 .ptx emitted)"

echo "[3/3] Compiling tile_1barrier_pingpong.mlw (expect PASS via parity proof)..."
"$MALLOW" build --deny-unsafe --emit ptx -o "$PTX_1P" "$SCRIPT_DIR/tile_1barrier_pingpong.mlw"
if [[ ! -s "$PTX_1P" ]]; then
  echo "FATAL: tile_1barrier_pingpong.mlw did not emit PTX" >&2
  exit 1
fi
BAR_1P="$(grep -c 'bar\.sync' "$PTX_1P" || true)"
echo "  -> PASS (bar.sync count in PTX: $BAR_1P)"

if command -v ptxas >/dev/null 2>&1; then
  echo ""
  echo "=== Optional ptxas -v Check (sm_120) ==="
  ptxas -v -arch=sm_120 "$PTX_2B" -o "$TMP_DIR/tile_2barrier.cubin" 2>&1 || true
  ptxas -v -arch=sm_120 "$PTX_1P" -o "$TMP_DIR/tile_1barrier_pingpong.cubin" 2>&1 || true
fi

echo ""
echo "=== Step 2: Build Zero-SDK CUDA Driver Harness (dlopen libcuda.so.1) ==="
"$CC" -O2 -std=c11 -fno-fast-math -Wall -Wextra -o "$BIN" "$SCRIPT_DIR/bench_pingpong.c" -ldl -lm
echo "  -> built $BIN (zero -lcuda)"

echo ""
echo "=== Step 3: Live GPU Parity & Paired Interleaved Benchmark ==="
"$BIN" "$PTX_2B" "$PTX_1P" \
  --wg 64 --rounds 256 --blocks "$BLOCKS" --cpu-blocks "$CPU_BLOCKS" \
  --pairs "$PAIRS" --warmup "$WARMUP" --seed "$SEED"
