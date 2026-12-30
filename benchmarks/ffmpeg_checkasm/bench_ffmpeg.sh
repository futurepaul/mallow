#!/usr/bin/env bash
set -euo pipefail

# benchmarks/ffmpeg_checkasm/bench_ffmpeg.sh
# End-to-end verification & checkasm benchmark harness for Mallow FFmpeg DSP kernels.
#
# Usage:
#   ./bench_ffmpeg.sh [--keep] [--seed N] [--runs N] [--ffmpeg-build DIR]

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CACHE_ROOT="${XDG_CACHE_HOME:-$HOME/.cache}"
MALLOW_BIN="${MALLOW_BIN:-}"
FFMPEG_BUILD="${FFMPEG_BUILD:-}"
KEEP_TMP=0
SEED="${SEED:-12345}"
RUNS="${RUNS:-3}"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --keep) KEEP_TMP=1; shift ;;
    --seed) SEED="$2"; shift 2 ;;
    --runs) RUNS="$2"; shift 2 ;;
    --ffmpeg-build) FFMPEG_BUILD="$2"; shift 2 ;;
    -h|--help)
      echo "Usage: $0 [--keep] [--seed N] [--runs N] [--ffmpeg-build DIR]"
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 1
      ;;
  esac
done

# Resolve the Mallow compiler before clearing PATH for direct kernel builds.
if [[ -z "$MALLOW_BIN" ]]; then
  if [[ -x "$SCRIPT_DIR/../../target/mallow" ]]; then
    MALLOW_BIN="$SCRIPT_DIR/../../target/mallow"
  elif [[ -x "$CACHE_ROOT/mallow/mallow" ]]; then
    MALLOW_BIN="$CACHE_ROOT/mallow/mallow"
  else
    MALLOW_BIN="mallow"
  fi
fi

if ! compiler="$(command -v "$MALLOW_BIN")"; then
  echo "Cannot find $MALLOW_BIN. Set MALLOW_BIN to the mallow compiler path." >&2
  exit 1
fi
MALLOW_BIN="$compiler"
export MALLOW_CERT_BIN=/bin/false

# Resolve the pre-built upstream FFmpeg checkasm tree.
if [[ -z "$FFMPEG_BUILD" ]]; then
  for candidate in \
    "$CACHE_ROOT/mallow/ffmpeg/build" \
    "$CACHE_ROOT/mallow-ffmpeg/build" \
    "$CACHE_ROOT/ffmpeg/build" \
    "$CACHE_ROOT"/*ffmpeg*/build; do
    if [[ -x "$candidate/tests/checkasm/checkasm" ]]; then
      FFMPEG_BUILD="$candidate"
      break
    fi
  done
fi

if [[ -z "$FFMPEG_BUILD" || ! -x "$FFMPEG_BUILD/tests/checkasm/checkasm" ]]; then
  echo "Cannot find a pre-built FFmpeg checkasm tree. Set FFMPEG_BUILD or pass --ffmpeg-build DIR." >&2
  exit 1
fi

TMP_DIR="$(mktemp -d /tmp/mw_ffmpeg_checkasm.XXXXXX)"
CHECKASM_MW="$TMP_DIR/checkasm_mw"

cleanup() {
  if [[ "$KEEP_TMP" -eq 0 ]]; then
    rm -rf "$TMP_DIR"
  else
    echo "[keep] Preserved temp build dir: $TMP_DIR and binary: $CHECKASM_MW"
  fi
}
trap cleanup EXIT

MW_FILES=(
  "$SCRIPT_DIR/mw_pngdsp.mlw"
  "$SCRIPT_DIR/mw_audiodsp.mlw"
  "$SCRIPT_DIR/mw_llviddsp.mlw"
)

WRAPPED_SYMS=(
  ff_add_bytes_l2_sse2
  ff_png_add_paeth_prediction_ssse3
  ff_scalarproduct_int16_avx2
  ff_vector_clip_int32_sse4
  ff_vector_clipf_sse
  ff_add_bytes_avx2
  ff_add_left_pred_unaligned_avx2
  ff_add_median_pred_sse2
)

MW_SYMS=(
  mw_png_add_bytes_l2
  mw_png_add_paeth_prediction
  mw_audio_scalarproduct_int16
  mw_audio_vector_clip_int32
  mw_audio_vector_clipf
  mw_llvid_add_bytes
  mw_llvid_add_left_pred
  mw_llvid_add_median_pred
)

echo "Mallow compiler : $MALLOW_BIN"
echo "FFmpeg build    : $FFMPEG_BUILD"
echo ""

echo "========================================================================"
echo "1. Mallow Format, Lint & Mandatory In-Process Lean-4 MachCheck"
echo "========================================================================"
for f in "${MW_FILES[@]}"; do
  base="$(basename "$f" .mlw)"
  echo "--- $base.mlw ---"
  "$MALLOW_BIN" fmt --check "$f"
  "$MALLOW_BIN" lint "$f"
  "$MALLOW_BIN" check --deny-unsafe --certify-inproc --assumptions "$f"
done

echo ""
echo "========================================================================"
echo "2. Build Lean-verified ELF64 kernel objects and compile the C wrapper"
echo "========================================================================"
MW_OBJS=()
for f in "${MW_FILES[@]}"; do
  base="$(basename "$f" .mlw)"
  PATH="" MALLOW_CERT_BIN=/bin/false "$MALLOW_BIN" build --deny-unsafe --emit elf -o "$TMP_DIR/$base.o" "$f"
  obj_size="$(stat -c '%s' "$TMP_DIR/$base.o")"
  echo "  $base.o: ${obj_size} bytes (PATH=\"\" MALLOW_CERT_BIN=/bin/false)"
  MW_OBJS+=("$TMP_DIR/$base.o")
done

clang -fintegrated-as -O2 -Wall -Wextra -Werror -c -o "$TMP_DIR/mw_ffmpeg_wrap.o" "$SCRIPT_DIR/mw_ffmpeg_wrap.c"
MW_OBJS+=("$TMP_DIR/mw_ffmpeg_wrap.o")

echo ""
echo "========================================================================"
echo "3. Link $CHECKASM_MW Against Pre-Built FFmpeg with --wrap"
echo "========================================================================"
WRAP_FLAGS=()
for sym in "${WRAPPED_SYMS[@]}"; do
  WRAP_FLAGS+=("-Wl,--wrap=$sym")
done

# Extract FFmpeg's exact link command for tests/checkasm/checkasm from the build tree.
LINK_CMD="$(
  cd "$FFMPEG_BUILD" && \
  make V=1 -n -W tests/checkasm/checkasm.o tests/checkasm/checkasm | \
  grep -E ' -o tests/checkasm/checkasm ' | tail -n 1
)"
if [[ -z "$LINK_CMD" ]]; then
  echo "ERROR: Could not extract FFmpeg checkasm link command from $FFMPEG_BUILD" >&2
  exit 1
fi

# Replace `-o tests/checkasm/checkasm` with `-o "$CHECKASM_MW" <wrap flags> <mw objs>`
# Place our wrapper & Mallow .o files before libavcodec.a so --wrap resolves cleanly.
(
  cd "$FFMPEG_BUILD"
  # shellcheck disable=SC2086
  eval "${LINK_CMD/-o tests\/checkasm\/checkasm/-o $CHECKASM_MW ${WRAP_FLAGS[*]} ${MW_OBJS[*]}}"
)

echo "Verifying symbol interception in $CHECKASM_MW via nm..."
NM_OUT="$TMP_DIR/nm.txt"
nm "$CHECKASM_MW" > "$NM_OUT"

for sym in "${WRAPPED_SYMS[@]}"; do
  if ! grep -q " T __wrap_${sym}$" "$NM_OUT"; then
    echo "ERROR: Missing __wrap_${sym} in $CHECKASM_MW!" >&2
    exit 1
  fi
done
for sym in "${MW_SYMS[@]}"; do
  if ! grep -q " T ${sym}$" "$NM_OUT"; then
    echo "ERROR: Missing Mallow kernel ${sym} in $CHECKASM_MW!" >&2
    exit 1
  fi
done
echo "OK: All ${#WRAPPED_SYMS[@]} __wrap_ff_* and ${#MW_SYMS[@]} mw_* symbols verified in $CHECKASM_MW:"
grep -E " T (__wrap_ff_|mw_(png|audio|llvid)_)" "$NM_OUT" | sed 's/^/  /'

echo ""
echo "========================================================================"
echo "4. Run FFmpeg checkasm Correctness + Benchmark (Stock vs Mallow)"
echo "   Seed=$SEED, Runs=$RUNS"
echo "========================================================================"

STOCK_BIN="$FFMPEG_BUILD/tests/checkasm/checkasm"
TESTS=(png audiodsp llviddsp)

for t in "${TESTS[@]}"; do
  echo ""
  echo "--- Correctness check: --test=$t (seed $SEED) ---"
  "$STOCK_BIN" --test="$t" "$SEED"
  "$CHECKASM_MW" --test="$t" "$SEED"
done

STOCK_LOG="$TMP_DIR/stock_bench.log"
MW_LOG="$TMP_DIR/mw_bench.log"
: > "$STOCK_LOG"
: > "$MW_LOG"

for run in $(seq 1 "$RUNS"); do
  echo ""
  echo "--- Benchmark pass $run/$RUNS (seed $SEED) ---"
  for t in "${TESTS[@]}"; do
    echo "=== RUN $run TEST $t ===" >> "$STOCK_LOG"
    "$STOCK_BIN" --test="$t" --bench "$SEED" >> "$STOCK_LOG"
    echo "=== RUN $run TEST $t ===" >> "$MW_LOG"
    "$CHECKASM_MW" --test="$t" --bench "$SEED" >> "$MW_LOG"
  done
done

echo ""
echo "========================================================================"
echo "5. Side-by-Side Comparison (Median of $RUNS runs, seed=$SEED)"
echo "========================================================================"

python3 - "$STOCK_LOG" "$MW_LOG" << 'PYEOF'
import re
import statistics
import sys

stock_path, mw_path = sys.argv[1], sys.argv[2]

def parse_bench(path):
    data = {}
    pat = re.compile(r"^\s*([A-Za-z0-9_.-]+):\s+([0-9]+(?:\.[0-9]+)?)")
    with open(path) as f:
        for line in f:
            m = pat.match(line)
            if m:
                name, val = m.group(1), float(m.group(2))
                data.setdefault(name, []).append(val)
    return {k: statistics.median(v) for k, v in data.items()}

stock = parse_bench(stock_path)
mw = parse_bench(mw_path)

rows = [
    ("png",      "add_bytes_l2 (4096B)",        "add_bytes_l2_4096_c",              "add_bytes_l2_4096_sse2"),
    ("png",      "add_paeth_prediction (bpp=3)", "add_paeth_prediction_3_c",        "add_paeth_prediction_3_ssse3"),
    ("png",      "add_paeth_prediction (bpp=4)", "add_paeth_prediction_4_c",        "add_paeth_prediction_4_ssse3"),
    ("png",      "add_paeth_prediction (bpp=6)", "add_paeth_prediction_6_c",        "add_paeth_prediction_6_ssse3"),
    ("png",      "add_paeth_prediction (bpp=8)", "add_paeth_prediction_8_c",        "add_paeth_prediction_8_ssse3"),
    ("audiodsp", "scalarproduct_int16 (4096)",   "audiodsp.scalarproduct_int16_c",  "audiodsp.scalarproduct_int16_avx2"),
    ("audiodsp", "vector_clip_int32 (4096)",     "audiodsp.vector_clip_int32_c",    "audiodsp.vector_clip_int32_sse4"),
    ("audiodsp", "vector_clipf (4096)",          "audiodsp.vector_clipf_c",         "audiodsp.vector_clipf_sse"),
    ("llviddsp", "add_bytes",                    "add_bytes_c",                     "add_bytes_avx2"),
    ("llviddsp", "add_left_pred (zero)",         "add_left_pred_zero_c",            "add_left_pred_zero_avx2"),
    ("llviddsp", "add_left_pred (rnd_acc)",      "add_left_pred_rnd_acc_c",         "add_left_pred_rnd_acc_avx2"),
    ("llviddsp", "add_median_pred",              "add_median_pred_c",               "add_median_pred_sse2"),
]

header = f"| {'Component':<9} | {'Kernel':<29} | {'FFmpeg C (cyc)':>14} | {'FFmpeg NASM (cyc)':>17} | {'Mallow Lean (cyc)':>17} | {'vs NASM':>10} | {'checkasm':<8} |"
sep    = f"|{'-'*11}|{'-'*31}|{'-'*16}|{'-'*19}|{'-'*19}|{'-'*12}|{'-'*10}|"
print(header)
print(sep)
for comp, label, c_key, asm_key in rows:
    c_val = stock.get(c_key)
    nasm_val = stock.get(asm_key)
    mw_val = mw.get(asm_key)
    if c_val is None or nasm_val is None or mw_val is None:
        print(f"| {comp:<9} | {label:<29} | {'N/A':>14} | {'N/A':>17} | {'N/A':>17} | {'N/A':>10} | {'MISSING':<8} |")
        continue
    ratio = nasm_val / mw_val
    ratio_str = f"{ratio:.2f}x"
    print(f"| {comp:<9} | {label:<29} | {c_val:>14.1f} | {nasm_val:>17.1f} | {mw_val:>17.1f} | {ratio_str:>10} | {'PASS':<8} |")
PYEOF
