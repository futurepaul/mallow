#!/usr/bin/env bash
# The half of run_bloodshot_colab.sh that runs on the GPU machine. It works on any Linux x86-64
# machine with an NVIDIA driver, so you can rehearse it at home, from the repository root:
#
#   benchmarks/colab/bloodshot_remote.sh COMMIT FRAMES OUT_DIR
set -euo pipefail
commit=$1 frames=$2 out=$3
packages=(audio bloom blur cinema search)
mkdir -p "$out"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

nvidia-smi --query-gpu=name,compute_cap,driver_version,memory.total --format=csv,noheader | head -n 1 >"$out/gpu.txt"
cat "$out/gpu.txt"

flags=(-std=c11 -O2 -march=x86-64 -Wall -Wextra)
includes=() sources=()
: >"$out/guards.txt"
for p in "${packages[@]}"; do
    vendor=(pkg/"$p"/vendor/*.c pkg/"$p"/vendor/*.S)
    includes+=("-Ipkg/$p/include") sources+=("${vendor[@]}")
    cc "${flags[@]}" "pkg/$p/guard_test.c" "${vendor[@]}" -ldl -lpthread -lm -o "$tmp/guard"
    "$tmp/guard"
    echo "$p" >>"$out/guards.txt"
done

# Fails if the packages cannot use the GPU, so a CPU fallback never ends up in the GPU column.
cc "${flags[@]}" "${includes[@]}" benchmarks/colab/film_bench.c "${sources[@]}" -ldl -lpthread -lm -o "$tmp/film_bench"
"$tmp/film_bench" "$frames" >"$out/film.json"

python3 - "$out" "$commit" <<'PY'
import json, pathlib, re, sys
out, commit = pathlib.Path(sys.argv[1]), sys.argv[2]
film = json.loads((out / "film.json").read_text())
name, cap, driver, memory = [x.strip() for x in (out / "gpu.txt").read_text().split(",")]
cpu = re.search(r"model name\s*:\s*(.+)", pathlib.Path("/proc/cpuinfo").read_text())[1]
guards = (out / "guards.txt").read_text().split()
result = {"commit": commit, "gpu": name, "compute_capability": cap, "driver": driver, "memory": memory, "cpu": cpu,
          "guard_tests_passed": guards, "frames": film["frames"], "results": film["results"]}
(out / "results.json").write_text(json.dumps(result, indent=1) + "\n")

tiers = ["scalar", "base", "avx2", "avx512"]
cases = {}
for r in film["results"]:
    cases.setdefault(r["case"], {})["gpu" if r["engine"].startswith("gpu") else r["engine"]] = r
ms = lambda r: f"{r['median_ms']:.3f}" if r else "—"
md = [f"# Mallow film kernels on {name}", "",
      f"Mallow `{commit}`, compute capability {cap}, driver {driver}, CPU {cpu}.",
      f"Guard-page and GPU parity tests passed: {', '.join(guards)}.", "",
      f"Median milliseconds per call, {film['frames']} calls for each film frame. CPU columns use one thread. "
      "GPU times include both copies over PCIe, except the byte count, whose data stays in VRAM.", "",
      "| Work | C scalar | Base | AVX2 | AVX-512 | GPU | GPU vs fastest CPU tier |",
      "| --- | ---: | ---: | ---: | ---: | ---: | ---: |"]
for case, by in cases.items():
    best = min((by[t]["median_ms"] for t in tiers if t in by), default=None)
    ratio = f"{best / by['gpu']['median_ms']:.2f}×" if best else "—"
    md.append(f"| {case} | " + " | ".join(ms(by.get(t)) for t in tiers) + f" | {ms(by['gpu'])} | {ratio} |")
(out / "results.md").write_text("\n".join(md) + "\n")
PY
cat "$out/results.md"
