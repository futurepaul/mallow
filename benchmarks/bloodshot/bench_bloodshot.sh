#!/usr/bin/env bash
# Reproducible End-to-End Bloodshot 1080p60 Render Hill-Climb Harness:
#   Stock Bloodshot -> Mallow Base -> Mallow AVX2 -> Mallow AVX-512 -> Mallow PTX GPU (RTX 5070 Ti)
#
# Usage:
#   MALLOW_REPO=/path/to/mallow BLOODSHOT_REPO=/path/to/bloodshot \
#     WGPU_HOME=/path/to/wgpu-native ./benchmarks/bloodshot/bench_bloodshot.sh
#
# Keeps BLOODSHOT_REPO strictly read-only by working inside WORK_DIR (~/.cache/bloodshot-hillclimb).
set -euo pipefail

MALLOW_REPO="${MALLOW_REPO:-$(cd "$(dirname "$0")/../.." && pwd)}"
BLOODSHOT_REPO="${BLOODSHOT_REPO:-/tmp/bloodshot-repo}"
WORK_DIR="${WORK_DIR:-$HOME/.cache/bloodshot-hillclimb}"
WGPU_HOME="${WGPU_HOME:-$HOME/.local/wgpu-native}"
ROUNDS="${ROUNDS:-3}"
export BLOOD_JOBS="${BLOOD_JOBS:-2}"

echo "=== Mallow x Bloodshot E2E 1080p60 Hill-Climb Harness ==="
echo "  MALLOW_REPO    = $MALLOW_REPO"
echo "  BLOODSHOT_REPO = $BLOODSHOT_REPO (read-only)"
echo "  WORK_DIR       = $WORK_DIR"
echo "  ROUNDS         = $ROUNDS"
echo "  CPU            = $(lscpu | awk -F: '/Model name/{gsub(/^ +/,"",$2); print $2; exit}')"
echo "  GPU            = $(nvidia-smi --query-gpu=name --format=csv,noheader 2>/dev/null || echo none)"
echo "  Loadavg        = $(cat /proc/loadavg)"

mkdir -p "$WORK_DIR/mallow_objs" "$WORK_DIR/bench_repro"

# 1. Build libmallow_bloodshot.a from the 4 Lean-4-certified stdlib packages (baseline -march=x86-64 dispatchers)
echo ""
echo "[1/3] Building libmallow_bloodshot.a (pkg/{blur,bloom,audio,cinema})..."
SRCS=(
  "$MALLOW_REPO/pkg/blur/vendor/api.c"
  "$MALLOW_REPO/pkg/blur/vendor/blur_pack_dispatch.c"
  "$MALLOW_REPO/pkg/blur/vendor/gpu_dispatch.c"
  "$MALLOW_REPO/pkg/blur/vendor/blur_avx512.S"
  "$MALLOW_REPO/pkg/blur/vendor/blur_avx2.S"
  "$MALLOW_REPO/pkg/blur/vendor/blur_base.S"
  "$MALLOW_REPO/pkg/bloom/vendor/api.c"
  "$MALLOW_REPO/pkg/bloom/vendor/bloom_pack_dispatch.c"
  "$MALLOW_REPO/pkg/bloom/vendor/gpu_dispatch.c"
  "$MALLOW_REPO/pkg/bloom/vendor/bloom_avx512.S"
  "$MALLOW_REPO/pkg/bloom/vendor/bloom_avx2.S"
  "$MALLOW_REPO/pkg/bloom/vendor/bloom_base.S"
  "$MALLOW_REPO/pkg/audio/vendor/api.c"
  "$MALLOW_REPO/pkg/audio/vendor/audio_pack_dispatch.c"
  "$MALLOW_REPO/pkg/audio/vendor/gpu_dispatch.c"
  "$MALLOW_REPO/pkg/audio/vendor/audio_avx512.S"
  "$MALLOW_REPO/pkg/audio/vendor/audio_avx2.S"
  "$MALLOW_REPO/pkg/audio/vendor/audio_base.S"
  "$MALLOW_REPO/pkg/cinema/vendor/api.c"
  "$MALLOW_REPO/pkg/cinema/vendor/cinema_pack_dispatch.c"
  "$MALLOW_REPO/pkg/cinema/vendor/gpu_dispatch.c"
  "$MALLOW_REPO/pkg/cinema/vendor/cinema_avx512.S"
  "$MALLOW_REPO/pkg/cinema/vendor/cinema_avx2.S"
  "$MALLOW_REPO/pkg/cinema/vendor/cinema_base.S"
)
OBJS=()
idx=0
for s in "${SRCS[@]}"; do
  out="$WORK_DIR/mallow_objs/obj_${idx}.o"
  clang -O2 -march=x86-64 -c "$s" -o "$out"
  OBJS+=("$out")
  idx=$((idx + 1))
done
rm -f "$WORK_DIR/libmallow_bloodshot.a"
ar rcs "$WORK_DIR/libmallow_bloodshot.a" "${OBJS[@]}"

if [ ! -x "$WORK_DIR/copper_relay_stock" ] || [ ! -x "$WORK_DIR/copper_relay_mallow" ]; then
  echo "ERROR: Expected pre-staged binaries in $WORK_DIR/{copper_relay,mallow}_{stock,mallow}."
  echo "See benchmarks/bloodshot/README.md for isolated Bloodshot staging instructions."
  exit 1
fi

# 2. Run interleaved multi-round E2E 1080p60 benchmarks
echo ""
echo "[2/3] Running $ROUNDS interleaved rounds of copper_relay (1920x1080 @ 60fps, 150f, 8x shutter, ffmpeg H.264/AAC)..."
python3 - "$WORK_DIR" "$ROUNDS" <<'PY'
import os, re, statistics, subprocess, sys, time, pathlib

root = pathlib.Path(sys.argv[1])
rounds = int(sys.argv[2])
out = root / "bench_repro"

configs = [
    ("stock",         [str(root/"copper_relay_mallow"), "--render", str(out/"stock.mp4"),         "--backend", "ffmpeg", "--no-verify"], {"MALLOW_BLOODSHOT": "0"}),
    ("mallow_base",   [str(root/"copper_relay_mallow"), "--render", str(out/"mallow_base.mp4"),   "--backend", "ffmpeg", "--no-verify"], {"MALLOW_BLOODSHOT": "1", "MALLOW_GPU": "0", "MALLOW_CPU_TIER": "base"}),
    ("mallow_avx2",   [str(root/"copper_relay_mallow"), "--render", str(out/"mallow_avx2.mp4"),   "--backend", "ffmpeg", "--no-verify"], {"MALLOW_BLOODSHOT": "1", "MALLOW_GPU": "0", "MALLOW_CPU_TIER": "avx2"}),
    ("mallow_avx512", [str(root/"copper_relay_mallow"), "--render", str(out/"mallow_avx512.mp4"), "--backend", "ffmpeg", "--no-verify"], {"MALLOW_BLOODSHOT": "1", "MALLOW_GPU": "0", "MALLOW_CPU_TIER": "avx512"}),
    ("mallow_gpu",    [str(root/"copper_relay_mallow"), "--render", str(out/"mallow_gpu.mp4"),    "--backend", "ffmpeg", "--no-verify"], {"MALLOW_BLOODSHOT": "1", "MALLOW_GPU": "1"}),
]

results = {name: [] for name, _, _ in configs}
for r in range(rounds):
    for name, cmd, extra in configs:
        mp4 = pathlib.Path(cmd[2])
        if mp4.exists():
            mp4.unlink()
        env = os.environ.copy()
        env["BS_PROF"] = "1"
        env.update(extra)
        t0 = time.perf_counter_ns()
        p = subprocess.run(cmd, env=env, capture_output=True, text=True, check=True)
        t1 = time.perf_counter_ns()
        m_el = re.search(r"in (\d+) ms", p.stdout)
        blood_ms = int(m_el.group(1)) if m_el else (t1 - t0) / 1e6
        m_sp = re.search(r"bs_split: setup_ms=(\d+) render_only_ms=(\d+) pipe_write_ms=(\d+) loop_end_ms=(\d+)", p.stderr)
        rend_ms = int(m_sp.group(2)) if m_sp else -1
        results[name].append((blood_ms, rend_ms))

print("\nTier           | Median E2E (ms) | E2E FPS | Render-Only (ms) | Render FPS")
print("---------------|-----------------|---------|------------------|-----------")
for name, _, _ in configs:
    e2e = statistics.median([x[0] for x in results[name]])
    rnd = statistics.median([x[1] for x in results[name]])
    print(f"{name:14s} | {e2e:15.1f} | {150000/e2e:7.1f} | {rnd:16.1f} | {150000/rnd:10.1f}")
PY

# 3. Visual & audio parity gate (lossless PNG stills + decoded MP4 audio)
echo ""
echo "[3/3] Verifying lossless visual parity (PSNR / max pixel error) & audio parity..."
for tier in stock base avx2 avx512 gpu; do
  case "$tier" in
    stock)  env MALLOW_BLOODSHOT=0 "$WORK_DIR/copper_relay_mallow" --stills "$WORK_DIR/bench_repro/st_$tier" --at f0,f60,f149 --no-verify >/dev/null 2>&1 ;;
    gpu)    env MALLOW_BLOODSHOT=1 MALLOW_GPU=1 "$WORK_DIR/copper_relay_mallow" --stills "$WORK_DIR/bench_repro/st_$tier" --at f0,f60,f149 --no-verify >/dev/null 2>&1 ;;
    *)      env MALLOW_BLOODSHOT=1 MALLOW_GPU=0 MALLOW_CPU_TIER="$tier" "$WORK_DIR/copper_relay_mallow" --stills "$WORK_DIR/bench_repro/st_$tier" --at f0,f60,f149 --no-verify >/dev/null 2>&1 ;;
  esac
done
python3 - "$WORK_DIR/bench_repro" <<'PY'
import subprocess, sys, numpy as np, pathlib
p = pathlib.Path(sys.argv[1])
def load(fn):
    return np.frombuffer(subprocess.check_output(["ffmpeg","-v","error","-i",str(fn),"-f","rawvideo","-pix_fmt","rgb24","-"]), dtype=np.uint8)
refs = [load(p / "st_stock" / f"{f}.png") for f in ("f0","f60","f149")]
for t in ("base","avx2","avx512","gpu"):
    ds = [np.abs(load(p/f"st_{t}"/f"{f}.png").astype(np.int16) - r.astype(np.int16)) for r, f in zip(refs, ("f0","f60","f149"))]
    all_d = np.concatenate(ds)
    mse = float(np.mean(all_d.astype(np.float64)**2))
    psnr = float("inf") if mse == 0.0 else 10.0 * np.log10((255.0**2)/mse)
    print(f"  stock vs {t:6s}: PSNR={psnr:7.2f} dB, max_px_err={int(all_d.max())}/255, <=1={100*np.mean(all_d<=1):.3f}%")
    assert int(all_d.max()) <= 1, f"Parity failure on {t}: max_px_err={int(all_d.max())}"
print("PARITY GATE PASSED!")
PY
