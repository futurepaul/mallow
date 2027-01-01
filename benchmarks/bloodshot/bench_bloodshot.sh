#!/usr/bin/env bash
# Reproducible End-to-End Bloodshot 1080p60 Self-Benchmax & Parity Harness:
#   stock_unmodified -> patched_off (MALLOW_BLOODSHOT=0) -> mallow_base -> mallow_avx2 -> mallow_avx512 -> mallow_gpu
#
# Features:
#   - Times BOTH unmodified stock Bloodshot (STOCK_BIN) AND patched-off (MALLOW_BIN with MALLOW_BLOODSHOT=0)
#     plus all Mallow CPU SIMD and PTX GPU tiers.
#   - Randomized interleaved rounds with warmup, medians, IQRs, and 95% paired bootstrap CIs.
#   - Prints SHA-256 of both executables, hardware/library dispatch probe, and observed runtime kernel/fallback state.
#   - Verifies BOTH lossless PNG stills (--stills) AND full decoded MP4 YUV PSNR/SSIM + 48 kHz PCM audio parity
#     against stock_unmodified via ffmpeg.
#   - Generalized for ANY Bloodshot film pair (copper_relay, mallow, mallow_enabler, etc.) via environment variables.
#
# Example usage:
#   # Default copper_relay (5 rounds):
#   ./benchmarks/bloodshot/bench_bloodshot.sh
#
#   # Release-grade 15-round run on copper_relay:
#   ROUNDS=15 WARMUP=1 ./benchmarks/bloodshot/bench_bloodshot.sh
#
#   # Any custom Bloodshot film pair (e.g. launch film mallow_enabler):
#   FILM_NAME=mallow_enabler \
#   STOCK_BIN=/path/to/mallow_enabler_stock \
#   MALLOW_BIN=/path/to/mallow_enabler_mallow \
#   FRAMES=auto \
#   STILL_FRAMES=f0,f30,f60,f90,f120,f149 \
#   ROUNDS=15 \
#   ./benchmarks/bloodshot/bench_bloodshot.sh
set -euo pipefail

MALLOW_REPO="${MALLOW_REPO:-$(cd "$(dirname "$0")/../.." && pwd)}"
WORK_DIR="${WORK_DIR:-$HOME/.cache/bloodshot-hillclimb}"
FILM_NAME="${FILM_NAME:-copper_relay}"
STOCK_BIN="${STOCK_BIN:-$WORK_DIR/${FILM_NAME}_stock}"
MALLOW_BIN="${MALLOW_BIN:-$WORK_DIR/${FILM_NAME}_mallow}"
FRAMES="${FRAMES:-auto}"
STILL_FRAMES="${STILL_FRAMES:-f0,f30,f60,f90,f120,f149}"
RENDER_BACKEND="${RENDER_BACKEND:-ffmpeg}"
EXTRA_RENDER_ARGS="${EXTRA_RENDER_ARGS:-}"
ROUNDS="${ROUNDS:-5}"
WARMUP="${WARMUP:-1}"
SEED="${SEED:-42}"
BOOT_SAMPLES="${BOOT_SAMPLES:-10000}"
TIERS="${TIERS:-stock_unmodified,patched_off,mallow_base,mallow_avx2,mallow_avx512,mallow_gpu}"
OUT_DIR="${OUT_DIR:-$WORK_DIR/bench_repro_${FILM_NAME}}"
BUILD_LIB="${BUILD_LIB:-1}"
MAX_STILL_ERR="${MAX_STILL_ERR:-1}"
MIN_MP4_SSIM="${MIN_MP4_SSIM:-0.995}"
MAX_AUDIO_DELTA="${MAX_AUDIO_DELTA:-1e-6}"
export BLOOD_JOBS="${BLOOD_JOBS:-2}"

mkdir -p "$OUT_DIR"

CPU_MODEL="$(lscpu | awk -F: '/Model name/{gsub(/^ +/,"",$2); print $2; exit}')"
CPU_COUNT="$(nproc 2>/dev/null || echo unknown)"
GPU_INFO="$(nvidia-smi --query-gpu=name,driver_version,memory.total --format=csv,noheader 2>/dev/null || echo none)"
KERNEL_VER="$(uname -r)"
FFMPEG_VER="$(ffmpeg -version 2>/dev/null | head -n 1 || echo unknown)"
MALLOW_REV="$(git -C "$MALLOW_REPO" rev-parse --short HEAD 2>/dev/null || echo unknown)"
LOADAVG_START="$(cat /proc/loadavg)"

echo "=== Mallow x Bloodshot E2E Self-Benchmax & Parity Harness ==="
echo "  FILM_NAME      = $FILM_NAME"
echo "  MALLOW_REPO    = $MALLOW_REPO (rev $MALLOW_REV)"
echo "  STOCK_BIN      = $STOCK_BIN"
echo "  MALLOW_BIN     = $MALLOW_BIN"
echo "  OUT_DIR        = $OUT_DIR"
echo "  ROUNDS         = $ROUNDS (warmup=$WARMUP, seed=$SEED, bootstrap=$BOOT_SAMPLES)"
echo "  TIERS          = $TIERS"
echo "  STILL_FRAMES   = $STILL_FRAMES"
echo "  RENDER_BACKEND = $RENDER_BACKEND ${EXTRA_RENDER_ARGS:+($EXTRA_RENDER_ARGS)}"
echo "  CPU            = $CPU_MODEL ($CPU_COUNT logical threads)"
echo "  GPU            = $GPU_INFO"
echo "  Kernel         = $KERNEL_VER"
echo "  FFmpeg         = $FFMPEG_VER"
echo "  Loadavg (init) = $LOADAVG_START"

for bin_var in STOCK_BIN MALLOW_BIN; do
  bin_path="${!bin_var}"
  if [ ! -x "$bin_path" ]; then
    echo "ERROR: $bin_var is missing or not executable: $bin_path" >&2
    echo "Set STOCK_BIN and MALLOW_BIN (or stage $WORK_DIR/${FILM_NAME}_{stock,mallow})." >&2
    exit 1
  fi
done

STOCK_SHA256="$(sha256sum "$STOCK_BIN" | awk '{print $1}')"
MALLOW_SHA256="$(sha256sum "$MALLOW_BIN" | awk '{print $1}')"
STOCK_BYTES="$(stat -c %s "$STOCK_BIN")"
MALLOW_BYTES="$(stat -c %s "$MALLOW_BIN")"

echo ""
echo "[1/4] Executable identity & dispatch probe..."
echo "  STOCK_BIN  sha256 = $STOCK_SHA256 ($STOCK_BYTES bytes)"
echo "  MALLOW_BIN sha256 = $MALLOW_SHA256 ($MALLOW_BYTES bytes)"
if [ "$STOCK_SHA256" = "$MALLOW_SHA256" ]; then
  echo "  WARNING: STOCK_BIN and MALLOW_BIN have identical SHA-256 hashes!" >&2
fi

STOCK_HAS_HOOK=0
MALLOW_HAS_HOOK=0
if grep -qa "MALLOW_BLOODSHOT" "$STOCK_BIN"; then STOCK_HAS_HOOK=1; fi
if grep -qa "MALLOW_BLOODSHOT" "$MALLOW_BIN"; then MALLOW_HAS_HOOK=1; fi
echo "  Hook check: STOCK_BIN MALLOW_BLOODSHOT symbol=$STOCK_HAS_HOOK (expect 0), MALLOW_BIN=$MALLOW_HAS_HOOK (expect 1)"

PROBE_BIN=""
if [ "$BUILD_LIB" = "1" ]; then
  echo "  Building $OUT_DIR/libmallow_bloodshot.a (pkg/{blur,bloom,audio,cinema}, baseline -march=x86-64)..."
  mkdir -p "$OUT_DIR/mallow_objs"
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
    out="$OUT_DIR/mallow_objs/obj_${idx}.o"
    clang -O2 -march=x86-64 -c "$s" -o "$out"
    OBJS+=("$out")
    idx=$((idx + 1))
  done
  rm -f "$OUT_DIR/libmallow_bloodshot.a"
  ar rcs "$OUT_DIR/libmallow_bloodshot.a" "${OBJS[@]}"
  LIB_SHA256="$(sha256sum "$OUT_DIR/libmallow_bloodshot.a" | awk '{print $1}')"
  echo "  libmallow_bloodshot.a sha256 = $LIB_SHA256"

  cat > "$OUT_DIR/mallow_probe.c" <<'C'
#include <stdio.h>
#include <stdint.h>
#include "mallow_cinema.h"
#include "mallow_blur.h"
#include "mallow_bloom.h"
#include "mallow_audio.h"

int main(void) {
    uint32_t hw = mw_cinema_hw_tier();
    uint32_t c_act = mw_cinema_active_tier();
    uint32_t b_act = mw_blur_active_tier();
    uint32_t m_act = mw_bloom_active_tier();
    uint32_t a_act = mw_audio_active_tier();
    int gpu_ok = mw_cinema_gpu_available();
    const char *gpu_name = gpu_ok ? mw_cinema_gpu_device_name() : "";
    printf("hw=%s cinema=%s blur=%s bloom=%s audio=%s gpu_avail=%d gpu_dev=%s\n",
           mw_cinema_tier_name(hw),
           mw_cinema_tier_name(c_act),
           mw_blur_tier_name(b_act),
           mw_bloom_tier_name(m_act),
           mw_audio_tier_name(a_act),
           gpu_ok,
           gpu_name ? gpu_name : "");
    return 0;
}
C
  clang -O2 -march=x86-64 \
    -I"$MALLOW_REPO/pkg/cinema/include" \
    -I"$MALLOW_REPO/pkg/blur/include" \
    -I"$MALLOW_REPO/pkg/bloom/include" \
    -I"$MALLOW_REPO/pkg/audio/include" \
    "$OUT_DIR/mallow_probe.c" "$OUT_DIR/libmallow_bloodshot.a" \
    -ldl -lpthread -lm -o "$OUT_DIR/mallow_probe"
  PROBE_BIN="$OUT_DIR/mallow_probe"
fi

echo ""
echo "[2/4] Running $WARMUP warmup + $ROUNDS randomized interleaved rounds of $FILM_NAME..."
python3 - \
  "$OUT_DIR" "$FILM_NAME" "$STOCK_BIN" "$MALLOW_BIN" "$ROUNDS" "$WARMUP" "$SEED" \
  "$BOOT_SAMPLES" "$TIERS" "$FRAMES" "$RENDER_BACKEND" "$EXTRA_RENDER_ARGS" \
  "$PROBE_BIN" "$STOCK_SHA256" "$MALLOW_SHA256" "$STOCK_HAS_HOOK" "$MALLOW_HAS_HOOK" \
  "$MALLOW_REV" "$CPU_MODEL" "$CPU_COUNT" "$GPU_INFO" "$KERNEL_VER" "$FFMPEG_VER" \
  "$LOADAVG_START" <<'PY'
import json, math, os, pathlib, random, re, shlex, statistics, subprocess, sys, time

(
    out_dir_s, film_name, stock_bin, mallow_bin, rounds_s, warmup_s, seed_s,
    boot_s, tiers_s, frames_s, backend, extra_args_s, probe_bin,
    stock_sha, mallow_sha, stock_hook_s, mallow_hook_s,
    mallow_rev, cpu_model, cpu_count, gpu_info, kernel_ver, ffmpeg_ver,
    loadavg_start,
) = sys.argv[1:25]

out_dir = pathlib.Path(out_dir_s)
rounds = int(rounds_s)
warmup = int(warmup_s)
seed = int(seed_s)
boot_samples = int(boot_s)
extra_args = shlex.split(extra_args_s) if extra_args_s.strip() else []
requested_tiers = [t.strip() for t in tiers_s.split(",") if t.strip()]

TIER_SPECS = {
    "stock_unmodified": {
        "bin": stock_bin,
        "unset": ["MALLOW_BLOODSHOT", "MALLOW_GPU", "MALLOW_CPU_TIER"],
        "env": {},
        "desc": "Unmodified Stock Bloodshot binary",
    },
    "patched_off": {
        "bin": mallow_bin,
        "unset": ["MALLOW_GPU", "MALLOW_CPU_TIER"],
        "env": {"MALLOW_BLOODSHOT": "0"},
        "desc": "Patched binary with MALLOW_BLOODSHOT=0 (C fallback)",
    },
    "mallow_base": {
        "bin": mallow_bin,
        "unset": [],
        "env": {"MALLOW_BLOODSHOT": "1", "MALLOW_GPU": "0", "MALLOW_CPU_TIER": "base"},
        "desc": "Mallow Lean-verified base (AVX1 scalar), GPU off",
    },
    "mallow_avx2": {
        "bin": mallow_bin,
        "unset": [],
        "env": {"MALLOW_BLOODSHOT": "1", "MALLOW_GPU": "0", "MALLOW_CPU_TIER": "avx2"},
        "desc": "Mallow Lean-verified AVX2+FMA3, GPU off",
    },
    "mallow_avx512": {
        "bin": mallow_bin,
        "unset": [],
        "env": {"MALLOW_BLOODSHOT": "1", "MALLOW_GPU": "0", "MALLOW_CPU_TIER": "avx512"},
        "desc": "Mallow Lean-verified AVX-512, GPU off",
    },
    "mallow_gpu": {
        "bin": mallow_bin,
        "unset": ["MALLOW_CPU_TIER"],
        "env": {"MALLOW_BLOODSHOT": "1", "MALLOW_GPU": "1"},
        "desc": "Mallow Lean-verified PTX GPU (resident VRAM, CPU fallback)",
    },
}

for t in requested_tiers:
    if t not in TIER_SPECS:
        raise SystemExit(f"Unknown tier '{t}'. Valid tiers: {', '.join(TIER_SPECS)}")

def make_env(spec):
    env = os.environ.copy()
    for k in spec["unset"]:
        env.pop(k, None)
    env["BS_PROF"] = "1"
    env.update(spec["env"])
    return env

def probe_dispatch(name, spec):
    if name == "stock_unmodified":
        return {"hw": "n/a", "active": "stock_c", "gpu_avail": 0, "gpu_dev": "", "fallback": "unmodified stock C"}
    if name == "patched_off":
        return {"hw": "n/a", "active": "stock_c", "gpu_avail": 0, "gpu_dev": "", "fallback": "MALLOW_BLOODSHOT=0 (stock C)"}
    if not probe_bin:
        return {"hw": "unknown", "active": spec["env"].get("MALLOW_CPU_TIER", "auto"), "gpu_avail": -1, "gpu_dev": "", "fallback": "probe skipped"}
    p = subprocess.run([probe_bin], env=make_env(spec), capture_output=True, text=True, check=True)
    line = p.stdout.strip()
    kv = {}
    for tok in line.split():
        if "=" in tok:
            k, v = tok.split("=", 1)
            kv[k] = v
    m_dev = re.search(r"gpu_dev=(.*)$", line)
    gpu_dev = m_dev.group(1).strip() if m_dev else ""
    gpu_avail = int(kv.get("gpu_avail", "0"))
    if spec["env"].get("MALLOW_GPU") == "1":
        fb = f"PTX GPU ({gpu_dev})" if gpu_avail else f"CPU fallback ({kv.get('cinema', 'unknown')})"
    else:
        fb = f"CPU {kv.get('cinema', 'unknown')} (MALLOW_GPU=0)"
    return {
        "hw": kv.get("hw", "unknown"),
        "active": kv.get("cinema", "unknown"),
        "blur": kv.get("blur", "unknown"),
        "bloom": kv.get("bloom", "unknown"),
        "audio": kv.get("audio", "unknown"),
        "gpu_avail": gpu_avail,
        "gpu_dev": gpu_dev,
        "fallback": fb,
    }

probes = {t: probe_dispatch(t, TIER_SPECS[t]) for t in requested_tiers}

PROF_RE = re.compile(r"^\s*([A-Za-z0-9_.]+)\s+([0-9]+(?:\.[0-9]+)?)\s+ms\s+\(\s*(\d+)\s+calls,", re.M)

def run_once(name):
    spec = TIER_SPECS[name]
    mp4 = out_dir / f"{name}.mp4"
    if mp4.exists():
        mp4.unlink()
    cmd = [spec["bin"], "--render", str(mp4), "--backend", backend, "--no-verify"] + extra_args
    env = make_env(spec)
    t0 = time.perf_counter_ns()
    p = subprocess.run(cmd, env=env, capture_output=True, text=True, check=True)
    t1 = time.perf_counter_ns()
    wall_ms = (t1 - t0) / 1e6

    m_el = re.search(r"in (\d+) ms", p.stdout)
    blood_ms = float(m_el.group(1)) if m_el else wall_ms

    m_fr = re.search(r"(\d+) frames", p.stdout)
    parsed_frames = int(m_fr.group(1)) if m_fr else None

    m_sp = re.search(r"bs_split: setup_ms=(\d+) render_only_ms=(\d+) pipe_write_ms=(\d+) loop_end_ms=(\d+)", p.stderr)
    split = None
    if m_sp:
        split = {
            "setup_ms": float(m_sp.group(1)),
            "render_only_ms": float(m_sp.group(2)),
            "pipe_write_ms": float(m_sp.group(3)),
            "loop_end_ms": float(m_sp.group(4)),
        }

    prof = {}
    for m in PROF_RE.finditer(p.stderr):
        prof[m.group(1)] = {"ms": float(m.group(2)), "calls": int(m.group(3))}

    return {
        "wall_ms": wall_ms,
        "blood_ms": blood_ms,
        "frames": parsed_frames,
        "split": split,
        "prof": prof,
    }

for w in range(warmup):
    order = list(requested_tiers)
    random.Random(seed - 1000 - w).shuffle(order)
    print(f"  Warmup {w+1}/{warmup} order: {', '.join(order)}", flush=True)
    for name in order:
        run_once(name)

samples = {t: [] for t in requested_tiers}
round_orders = []
for r in range(rounds):
    order = list(requested_tiers)
    random.Random(seed + r).shuffle(order)
    round_orders.append(order)
    row_bits = []
    for name in order:
        res = run_once(name)
        samples[name].append(res)
        row_bits.append(f"{name}={res['wall_ms']:.0f}ms")
    print(f"  Round {r+1:2d}/{rounds}: " + "  ".join(row_bits), flush=True)

loadavg_end = pathlib.Path("/proc/loadavg").read_text().strip()

# Resolve frame count
if frames_s.lower() == "auto":
    detected = None
    for t in requested_tiers:
        if samples[t] and samples[t][0]["frames"]:
            detected = samples[t][0]["frames"]
            break
    if detected is None:
        ref_mp4 = out_dir / f"{requested_tiers[0]}.mp4"
        out = subprocess.check_output(
            ["ffprobe", "-v", "error", "-select_streams", "v:0",
             "-show_entries", "stream=nb_frames", "-of", "default=nw=1:nk=1", str(ref_mp4)],
            text=True,
        ).strip()
        detected = int(out)
    n_frames = detected
else:
    n_frames = int(frames_s)

def percentile(sorted_vals, q):
    if not sorted_vals:
        return float("nan")
    pos = (len(sorted_vals) - 1) * q
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return sorted_vals[lo]
    return sorted_vals[lo] + (sorted_vals[hi] - sorted_vals[lo]) * (pos - lo)

def iqr(vals):
    sv = sorted(vals)
    return percentile(sv, 0.75) - percentile(sv, 0.25)

def paired_bootstrap_ratio_ci(ref_vals, cand_vals, n_boot, rng_seed):
    n = len(ref_vals)
    assert n == len(cand_vals) and n > 0
    point = statistics.median(ref_vals) / statistics.median(cand_vals)
    if n == 1:
        return point, point, point
    rng = random.Random(rng_seed)
    ratios = []
    for _ in range(n_boot):
        idxs = [rng.randrange(n) for _ in range(n)]
        r_med = statistics.median([ref_vals[i] for i in idxs])
        c_med = statistics.median([cand_vals[i] for i in idxs])
        ratios.append(r_med / c_med)
    ratios.sort()
    return point, percentile(ratios, 0.025), percentile(ratios, 0.975)

ref_name = "stock_unmodified" if "stock_unmodified" in requested_tiers else requested_tiers[0]
ref_wall = [s["wall_ms"] for s in samples[ref_name]]
ref_blood = [s["blood_ms"] for s in samples[ref_name]]
ref_cinema = [s["prof"].get("cinema_post_total", {}).get("ms") for s in samples[ref_name]]
has_ref_cinema = all(v is not None and v > 0 for v in ref_cinema)

print(f"\n=== Active Kernel & Fallback State ({film_name}, {n_frames} frames) ===")
print("Tier             | Binary     | Library Probe (CPU / GPU)                      | Runtime Path Observed (BS_PROF)")
print("-----------------|------------|------------------------------------------------|--------------------------------------------------")
runtime_states = {}
for t in requested_tiers:
    bin_lbl = "STOCK_BIN" if t == "stock_unmodified" else "MALLOW_BIN"
    pr = probes[t]
    probe_str = f"{pr['active']} / {pr['fallback']}"
    gpu_calls = [s["prof"].get("cinema.mallow_gpu", {}).get("calls", 0) + s["prof"].get("neg.mallow_gpu", {}).get("calls", 0) for s in samples[t]]
    row_calls = [s["prof"].get("cinema.cinema_row", {}).get("calls", 0) for s in samples[t]]
    post_calls = [s["prof"].get("cinema_post_total", {}).get("calls", 0) for s in samples[t]]
    med_gpu = int(statistics.median(gpu_calls))
    med_row = int(statistics.median(row_calls))
    med_post = int(statistics.median(post_calls))
    if t == "stock_unmodified":
        obs = f"unmodified C ({med_post}f cinema_post, 0 GPU)"
    elif t == "patched_off":
        obs = f"C fallback MALLOW_BLOODSHOT=0 ({med_post}f, 0 GPU)"
    elif med_gpu > 0:
        obs = f"PTX GPU active ({med_gpu} GPU calls, 0 CPU cinema_row)"
    else:
        obs = f"Mallow CPU {pr['active']} ({med_row} row calls, 0 GPU)"
    runtime_states[t] = {"probe": pr, "observed": obs, "med_gpu_calls": med_gpu, "med_row_calls": med_row, "med_post_calls": med_post}
    print(f"{t:16s} | {bin_lbl:10s} | {probe_str:46.46s} | {obs}")

print(f"\n=== End-to-End Timing Summary ({rounds} randomized interleaved rounds, baseline={ref_name}) ===")
print("Tier             | Wall E2E (ms) | IQR (ms) | E2E FPS | Speedup vs Stock [95% CI]     | Blood E2E | Render-Only | Cinema Post | Cinema Speedup [95% CI]")
print("-----------------|---------------|----------|---------|-------------------------------|-----------|-------------|-------------|-------------------------")

summary = {}
for idx, t in enumerate(requested_tiers):
    w_vals = [s["wall_ms"] for s in samples[t]]
    b_vals = [s["blood_ms"] for s in samples[t]]
    r_vals = [s["split"]["render_only_ms"] for s in samples[t] if s["split"] is not None]
    c_vals = [s["prof"].get("cinema_post_total", {}).get("ms") for s in samples[t]]
    has_c = all(v is not None and v > 0 for v in c_vals)

    w_med = statistics.median(w_vals)
    w_iqr = iqr(w_vals)
    b_med = statistics.median(b_vals)
    r_med = statistics.median(r_vals) if r_vals else None
    c_med = statistics.median(c_vals) if has_c else None

    if t == ref_name:
        sp_str = "1.00x (baseline)"
        sp_data = {"point": 1.0, "ci_lo": 1.0, "ci_hi": 1.0}
    else:
        pt, lo, hi = paired_bootstrap_ratio_ci(ref_wall, w_vals, boot_samples, seed + 100 + idx)
        sp_str = f"{pt:.2f}x [{lo:.2f}x, {hi:.2f}x]"
        sp_data = {"point": pt, "ci_lo": lo, "ci_hi": hi}

    if has_ref_cinema and has_c:
        if t == ref_name:
            csp_str = "1.00x (baseline)"
            csp_data = {"point": 1.0, "ci_lo": 1.0, "ci_hi": 1.0}
        else:
            cpt, clo, chi = paired_bootstrap_ratio_ci(ref_cinema, c_vals, boot_samples, seed + 200 + idx)
            csp_str = f"{cpt:.2f}x [{clo:.2f}x, {chi:.2f}x]"
            csp_data = {"point": cpt, "ci_lo": clo, "ci_hi": chi}
    else:
        csp_str = "—"
        csp_data = None

    b_sp_data = None
    if t != ref_name:
        bpt, blo, bhi = paired_bootstrap_ratio_ci(ref_blood, b_vals, boot_samples, seed + 300 + idx)
        b_sp_data = {"point": bpt, "ci_lo": blo, "ci_hi": bhi}

    r_str = f"{r_med:11.1f}" if r_med is not None else "          —"
    c_str = f"{c_med:11.1f}" if c_med is not None else "          —"
    print(f"{t:16s} | {w_med:13.1f} | {w_iqr:8.1f} | {n_frames*1000.0/w_med:7.1f} | {sp_str:29s} | {b_med:9.1f} | {r_str} | {c_str} | {csp_str}")

    summary[t] = {
        "wall_e2e_ms": {"median": w_med, "iqr": w_iqr, "min": min(w_vals), "max": max(w_vals), "samples": w_vals},
        "e2e_fps": n_frames * 1000.0 / w_med,
        "speedup_vs_ref": sp_data,
        "blood_e2e_ms": {"median": b_med, "iqr": iqr(b_vals), "samples": b_vals},
        "blood_speedup_vs_ref": b_sp_data,
        "render_only_ms": {"median": r_med, "iqr": iqr(r_vals), "samples": r_vals} if r_vals else None,
        "render_fps": (n_frames * 1000.0 / r_med) if r_med else None,
        "cinema_post_ms": {"median": c_med, "iqr": iqr(c_vals), "samples": c_vals} if has_c else None,
        "cinema_speedup_vs_ref": csp_data,
        "runtime_state": runtime_states[t],
    }

# Also report direct stock_unmodified vs patched_off ratio if both are present
if "stock_unmodified" in requested_tiers and "patched_off" in requested_tiers:
    pt, lo, hi = paired_bootstrap_ratio_ci(
        [s["wall_ms"] for s in samples["stock_unmodified"]],
        [s["wall_ms"] for s in samples["patched_off"]],
        boot_samples,
        seed + 999,
    )
    print(f"\n  Stock-vs-Off Check: stock_unmodified ({summary['stock_unmodified']['wall_e2e_ms']['median']:.1f} ms) "
          f"vs patched_off ({summary['patched_off']['wall_e2e_ms']['median']:.1f} ms) = {pt:.3f}x [{lo:.3f}x, {hi:.3f}x]")

# Per-pass BS_PROF median breakdown
passes = [
    "read_pixels",
    "cinema.load_plane",
    "cinema.glow_down",
    "cinema.blur_core",
    "cinema.blur_tail",
    "cinema.cinema_row",
    "cinema.mallow_gpu",
    "cinema_post_total",
    "neg_develop_total",
    "neg.mallow_gpu",
    "neg_expose.pt_render",
]
active_passes = [
    p for p in passes
    if any(samples[t][0]["prof"].get(p, {}).get("calls", 0) > 0 for t in requested_tiers)
]
if active_passes:
    print("\n=== Per-Pass BS_PROF Median Breakdown (ms) ===")
    hdr = f"{'Pass':22s} | " + " | ".join(f"{t:>16s}" for t in requested_tiers)
    print(hdr)
    print("-" * len(hdr))
    pass_medians = {}
    for p in active_passes:
        row_cells = []
        pass_medians[p] = {}
        for t in requested_tiers:
            vals = [s["prof"].get(p, {}).get("ms") for s in samples[t] if p in s["prof"]]
            if vals:
                m = statistics.median(vals)
                pass_medians[p][t] = m
                row_cells.append(f"{m:16.1f}")
            else:
                pass_medians[p][t] = None
                row_cells.append(f"{'—':>16s}")
        print(f"{p:22s} | " + " | ".join(row_cells))
else:
    pass_medians = {}

payload = {
    "meta": {
        "film_name": film_name,
        "frames": n_frames,
        "rounds": rounds,
        "warmup": warmup,
        "seed": seed,
        "boot_samples": boot_samples,
        "tiers": requested_tiers,
        "baseline": ref_name,
        "backend": backend,
        "extra_render_args": extra_args,
        "mallow_rev": mallow_rev,
        "stock_bin": {"path": stock_bin, "sha256": stock_sha, "has_mallow_hook": bool(int(stock_hook_s))},
        "mallow_bin": {"path": mallow_bin, "sha256": mallow_sha, "has_mallow_hook": bool(int(mallow_hook_s))},
        "host": {
            "cpu_model": cpu_model,
            "cpu_count": cpu_count,
            "gpu": gpu_info,
            "kernel": kernel_ver,
            "ffmpeg": ffmpeg_ver,
            "loadavg_start": loadavg_start,
            "loadavg_end": loadavg_end,
        },
    },
    "round_orders": round_orders,
    "summary": summary,
    "pass_medians_ms": pass_medians,
}
(out_dir / "results.json").write_text(json.dumps(payload, indent=2) + "\n")
print(f"\n  Loadavg (end)  = {loadavg_end}")
print(f"  Saved raw samples & CIs to {out_dir / 'results.json'}")
PY

# 3. Lossless PNG stills parity gate (against stock_unmodified)
echo ""
echo "[3/4] Verifying lossless PNG stills parity (--stills against stock_unmodified)..."
if [ "$STILL_FRAMES" != "none" ] && [ -n "$STILL_FRAMES" ]; then
  IFS=',' read -r -a TIER_ARR <<< "$TIERS"
  for tier in "${TIER_ARR[@]}"; do
    st_dir="$OUT_DIR/st_${tier}"
    rm -rf "$st_dir"
    case "$tier" in
      stock_unmodified)
        env -u MALLOW_BLOODSHOT -u MALLOW_GPU -u MALLOW_CPU_TIER \
          "$STOCK_BIN" --stills "$st_dir" --at "$STILL_FRAMES" --no-verify >/dev/null 2>&1
        ;;
      patched_off)
        env -u MALLOW_GPU -u MALLOW_CPU_TIER MALLOW_BLOODSHOT=0 \
          "$MALLOW_BIN" --stills "$st_dir" --at "$STILL_FRAMES" --no-verify >/dev/null 2>&1
        ;;
      mallow_gpu)
        env -u MALLOW_CPU_TIER MALLOW_BLOODSHOT=1 MALLOW_GPU=1 \
          "$MALLOW_BIN" --stills "$st_dir" --at "$STILL_FRAMES" --no-verify >/dev/null 2>&1
        ;;
      mallow_base|mallow_avx2|mallow_avx512)
        cpu_cap="${tier#mallow_}"
        env MALLOW_BLOODSHOT=1 MALLOW_GPU=0 MALLOW_CPU_TIER="$cpu_cap" \
          "$MALLOW_BIN" --stills "$st_dir" --at "$STILL_FRAMES" --no-verify >/dev/null 2>&1
        ;;
    esac
  done

  python3 - "$OUT_DIR" "$TIERS" "$STILL_FRAMES" "$MAX_STILL_ERR" <<'PY'
import json, pathlib, subprocess, sys
import numpy as np

out_dir = pathlib.Path(sys.argv[1])
tiers = [t.strip() for t in sys.argv[2].split(",") if t.strip()]
frames = [f.strip() for f in sys.argv[3].split(",") if f.strip()]
max_allowed = int(sys.argv[4])

ref_tier = "stock_unmodified" if "stock_unmodified" in tiers else tiers[0]

def load_rgb24(png_path):
    raw = subprocess.check_output(
        ["ffmpeg", "-v", "error", "-i", str(png_path), "-f", "rawvideo", "-pix_fmt", "rgb24", "-"]
    )
    return np.frombuffer(raw, dtype=np.uint8)

refs = [load_rgb24(out_dir / f"st_{ref_tier}" / f"{f}.png") for f in frames]
still_results = {}

print(f"  Reference: {ref_tier} ({len(frames)} lossless PNG stills: {','.join(frames)})")
print("  Comparison                          | Lossless PSNR | Max Err | Exact (0/255) | <= 1/255")
print("  ------------------------------------|---------------|---------|---------------|---------")
for t in tiers:
    if t == ref_tier:
        continue
    ds = []
    for r, f in zip(refs, frames):
        cand = load_rgb24(out_dir / f"st_{t}" / f"{f}.png")
        assert cand.shape == r.shape, f"Still shape mismatch on {t}/{f}: {cand.shape} != {r.shape}"
        ds.append(np.abs(cand.astype(np.int16) - r.astype(np.int16)))
    all_d = np.concatenate(ds)
    mse = float(np.mean(all_d.astype(np.float64) ** 2))
    psnr = float("inf") if mse == 0.0 else float(10.0 * np.log10((255.0 ** 2) / mse))
    max_err = int(all_d.max())
    pct_exact = float(100.0 * np.mean(all_d == 0))
    pct_le1 = float(100.0 * np.mean(all_d <= 1))
    psnr_s = "inf dB" if np.isinf(psnr) else f"{psnr:6.2f} dB"
    print(f"  {ref_tier} vs {t:16s} | {psnr_s:>13s} | {max_err:3d}/255 | {pct_exact:12.4f}% | {pct_le1:7.3f}%")
    still_results[t] = {
        "frames": frames,
        "psnr_db": "inf" if np.isinf(psnr) else psnr,
        "max_px_err": max_err,
        "exact_pct": pct_exact,
        "le1_pct": pct_le1,
    }
    assert max_err <= max_allowed, f"Still parity failure on {t}: max_px_err={max_err} > {max_allowed}"

res_path = out_dir / "results.json"
data = json.loads(res_path.read_text())
data["still_parity"] = {"reference": ref_tier, "results": still_results}
res_path.write_text(json.dumps(data, indent=2) + "\n")
print("  STILL PARITY GATE PASSED!")
PY
else
  echo "  Skipping stills (STILL_FRAMES=none)."
fi

# 4. Full decoded E2E MP4 YUV PSNR/SSIM + 48 kHz Stereo PCM audio parity gate (against stock_unmodified)
echo ""
echo "[4/4] Verifying full decoded MP4 YUV PSNR/SSIM & 48 kHz PCM audio parity (against stock_unmodified)..."
python3 - "$OUT_DIR" "$TIERS" "$MIN_MP4_SSIM" "$MAX_AUDIO_DELTA" <<'PY'
import hashlib, json, math, pathlib, re, subprocess, sys
import numpy as np

out_dir = pathlib.Path(sys.argv[1])
tiers = [t.strip() for t in sys.argv[2].split(",") if t.strip()]
min_ssim = float(sys.argv[3])
max_audio_delta = float(sys.argv[4])

ref_tier = "stock_unmodified" if "stock_unmodified" in tiers else tiers[0]
ref_mp4 = out_dir / f"{ref_tier}.mp4"

def file_sha256(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def probe_streams(mp4_path):
    raw = subprocess.check_output(
        ["ffprobe", "-v", "error",
         "-show_entries", "stream=codec_type,codec_name,width,height,nb_frames,r_frame_rate,sample_rate,channels",
         "-of", "json", str(mp4_path)],
        text=True,
    )
    info = json.loads(raw)
    v = next((s for s in info.get("streams", []) if s.get("codec_type") == "video"), None)
    a = next((s for s in info.get("streams", []) if s.get("codec_type") == "audio"), None)
    return v, a

def measure_psnr_ssim(cand_mp4, ref_mp4):
    p = subprocess.run(
        ["ffmpeg", "-v", "info", "-i", str(cand_mp4), "-i", str(ref_mp4),
         "-lavfi", "[0:v]split=2[c1][c2];[1:v]split=2[r1][r2];[c1][r1]psnr;[c2][r2]ssim", "-f", "null", "-"],
        capture_output=True, text=True, check=True,
    )
    m_psnr = re.search(r"PSNR\s+y:(\S+)\s+u:(\S+)\s+v:(\S+)\s+average:(\S+)", p.stderr)
    if not m_psnr:
        raise RuntimeError(f"Failed to parse ffmpeg PSNR output:\n{p.stderr[-600:]}")
    m_ssim = re.search(r"SSIM\s+Y:([0-9.]+).*?U:([0-9.]+).*?V:([0-9.]+).*?All:([0-9.]+)", p.stderr)
    if not m_ssim:
        raise RuntimeError(f"Failed to parse ffmpeg SSIM output:\n{p.stderr[-600:]}")
    return {
        "psnr_y": m_psnr.group(1), "psnr_u": m_psnr.group(2),
        "psnr_v": m_psnr.group(3), "psnr_avg": m_psnr.group(4),
        "ssim_y": float(m_ssim.group(1)), "ssim_u": float(m_ssim.group(2)),
        "ssim_v": float(m_ssim.group(3)), "ssim_all": float(m_ssim.group(4)),
    }

def decode_pcm_f32_48k(mp4_path):
    raw = subprocess.check_output(
        ["ffmpeg", "-v", "error", "-i", str(mp4_path),
         "-vn", "-f", "f32le", "-acodec", "pcm_f32le", "-ar", "48000", "-ac", "2", "-"]
    )
    return np.frombuffer(raw, dtype=np.float32)

def measure_lufs(mp4_path):
    p = subprocess.run(
        ["ffmpeg", "-v", "info", "-i", str(mp4_path), "-vn", "-af", "ebur128", "-f", "null", "-"],
        capture_output=True, text=True, check=True,
    )
    matches = re.findall(r"^\s*I:\s+(-?[0-9.]+)\s+LUFS", p.stderr, re.M)
    return float(matches[-1]) if matches else None

ref_v, ref_a = probe_streams(ref_mp4)
assert ref_v is not None, f"No video stream in {ref_mp4}"
ref_sha = file_sha256(ref_mp4)
ref_pcm = decode_pcm_f32_48k(ref_mp4) if ref_a is not None else None
ref_lufs = measure_lufs(ref_mp4) if ref_a is not None else None

print(f"  Reference MP4: {ref_tier}.mp4 (sha256={ref_sha[:12]}..., {ref_v.get('width')}x{ref_v.get('height')}, {ref_v.get('nb_frames')} frames"
      + (f", audio 48kHz stereo {len(ref_pcm)} samples, {ref_lufs:.1f} LUFS)" if ref_pcm is not None and ref_lufs is not None else ")"))
print("  Comparison                          | Frames | MP4 Bytes  | MP4 YUV PSNR | MP4 SSIM | Audio LUFS   | PCM Max Delta")
print("  ------------------------------------|--------|------------|--------------|----------|--------------|--------------")

mp4_results = {}
for t in tiers:
    if t == ref_tier:
        continue
    cand_mp4 = out_dir / f"{t}.mp4"
    cand_v, cand_a = probe_streams(cand_mp4)
    assert cand_v is not None, f"No video stream in {cand_mp4}"
    assert cand_v.get("width") == ref_v.get("width") and cand_v.get("height") == ref_v.get("height"), \
        f"Resolution mismatch on {t}: {cand_v} vs {ref_v}"
    assert cand_v.get("nb_frames") == ref_v.get("nb_frames"), \
        f"Frame count mismatch on {t}: {cand_v.get('nb_frames')} != {ref_v.get('nb_frames')}"

    cand_sha = file_sha256(cand_mp4)
    mp4_exact = (cand_sha == ref_sha)
    vs = measure_psnr_ssim(cand_mp4, ref_mp4)
    psnr_disp = "inf dB" if vs["psnr_avg"] == "inf" else f"{float(vs['psnr_avg']):.2f} dB"

    if ref_pcm is not None:
        assert cand_a is not None, f"Missing audio stream in {cand_mp4}"
        cand_pcm = decode_pcm_f32_48k(cand_mp4)
        assert len(cand_pcm) == len(ref_pcm), \
            f"PCM sample count mismatch on {t}: {len(cand_pcm)} != {len(ref_pcm)}"
        diff = np.abs(cand_pcm.astype(np.float64) - ref_pcm.astype(np.float64))
        max_delta = float(diff.max()) if len(diff) else 0.0
        rms_delta = float(math.sqrt(float(np.mean(diff ** 2)))) if len(diff) else 0.0
        cand_lufs = measure_lufs(cand_mp4)
        lufs_disp = f"{cand_lufs:6.1f} LUFS" if cand_lufs is not None else "n/a"
        delta_disp = f"{max_delta:.2e}"
    else:
        max_delta = None
        rms_delta = None
        cand_lufs = None
        lufs_disp = "no audio"
        delta_disp = "n/a"

    exact_disp = "byte-exact" if mp4_exact else "diff"
    print(f"  {ref_tier} vs {t:16s} | {str(cand_v.get('nb_frames')):>6s} | {exact_disp:>10s} | {psnr_disp:>12s} | {vs['ssim_all']:8.6f} | {lufs_disp:>12s} | {delta_disp:>13s}")

    mp4_results[t] = {
        "frames": int(cand_v.get("nb_frames")),
        "width": int(cand_v.get("width")),
        "height": int(cand_v.get("height")),
        "mp4_sha256": cand_sha,
        "mp4_byte_exact": mp4_exact,
        "yuv_psnr_avg": vs["psnr_avg"],
        "yuv_psnr_y": vs["psnr_y"],
        "yuv_psnr_u": vs["psnr_u"],
        "yuv_psnr_v": vs["psnr_v"],
        "yuv_ssim_all": vs["ssim_all"],
        "audio_samples": int(len(ref_pcm)) if ref_pcm is not None else 0,
        "audio_lufs": cand_lufs,
        "audio_max_sample_delta": max_delta,
        "audio_rms_delta": rms_delta,
    }
    tier_min_ssim = max(min_ssim, 0.9999) if t in ("patched_off", "mallow_avx2", "mallow_avx512", "mallow_gpu") else min_ssim
    assert vs["ssim_all"] >= tier_min_ssim, f"MP4 SSIM parity failure on {t}: {vs['ssim_all']} < {tier_min_ssim}"
    if max_delta is not None:
        assert max_delta <= max_audio_delta, f"Audio PCM parity failure on {t}: max_delta={max_delta:.2e} > {max_audio_delta:.2e}"

res_path = out_dir / "results.json"
data = json.loads(res_path.read_text())
data["mp4_parity"] = {
    "reference": ref_tier,
    "ref_mp4_sha256": ref_sha,
    "ref_video": ref_v,
    "ref_audio_lufs": ref_lufs,
    "ref_audio_samples": int(len(ref_pcm)) if ref_pcm is not None else 0,
    "results": mp4_results,
}
res_path.write_text(json.dumps(data, indent=2) + "\n")
print("  DECODED MP4 YUV + 48 kHz PCM PARITY GATE PASSED!")
PY
