#!/usr/bin/env bash
# The half of run_llm_colab.sh that runs on the GPU machine.
#
#   llm_remote.sh COMMIT LLAMA_COMMIT PROMPT GEN REPS ROUNDS OUT_DIR
#
# For a rehearsal, LLAMA_BENCH names a llama-bench you already have and MODEL_DIR a directory with
# the three GGUF files, so nothing is cloned, compiled or downloaded.
set -euo pipefail
commit=$1 llama_commit=$2 prompt=$3 gen=$4 reps=$5 rounds=$6 out=$7
hf=https://huggingface.co
models=(
    "smol $hf/bartowski/SmolLM2-360M-Instruct-GGUF/resolve/7be6f65f1db715fe5dc5a4634c0d459b4eed42ec/SmolLM2-360M-Instruct-Q4_K_M.gguf"
    "coder $hf/Qwen/Qwen2.5-Coder-0.5B-Instruct-GGUF/resolve/ebb2015119c907b064c512bf053e945850b5875f/qwen2.5-coder-0.5b-instruct-q4_k_m.gguf"
    "qwen $hf/Qwen/Qwen3-0.6B-GGUF/resolve/23749fefcc72300e3a2ad315e1317431b06b590a/Qwen3-0.6B-Q8_0.gguf"
)
work=$PWD model_dir=${MODEL_DIR:-$PWD/models}
mkdir -p "$out" "$model_dir"

nvidia-smi --query-gpu=name,compute_cap,driver_version,memory.total --format=csv,noheader | head -n 1 >"$out/gpu.txt"
cat "$out/gpu.txt"

echo "building the mallow-llm host"
mapfile -d '' objects < <(find build/kernels -name '*.o' -print0)
cc -std=gnu11 -O2 -ffp-contract=off -fno-fast-math -Isrc/host -Ibuild src/host/*.c src/gpu/*.c "${objects[@]}" \
    -lm -lpthread -ldl -o mallow-llm

if [[ -n ${LLAMA_BENCH:-} ]]; then
    llama=$LLAMA_BENCH
else
    echo "building llama.cpp $llama_commit with CUDA. This is the slow part"
    git init -q llama.cpp
    git -C llama.cpp fetch -q --depth 1 https://github.com/ggml-org/llama.cpp "$llama_commit"
    git -C llama.cpp checkout -q FETCH_HEAD
    # Its own defaults: Release, native CPU, CUDA kernels for the GPU in this machine.
    cmake -S llama.cpp -B llama.cpp/build -DCMAKE_BUILD_TYPE=Release -DGGML_CUDA=ON -DLLAMA_BUILD_TESTS=OFF \
        -DLLAMA_BUILD_SERVER=OFF -DLLAMA_BUILD_UI=OFF >"$out/llama-cmake.log" 2>&1 \
        || { tail -n 20 "$out/llama-cmake.log"; exit 1; }
    cmake --build llama.cpp/build --target llama-bench -j"$(nproc)" >"$out/llama-build.log" 2>&1 \
        || { tail -n 20 "$out/llama-build.log"; exit 1; }
    llama=$work/llama.cpp/build/bin/llama-bench
fi

names=()
for entry in "${models[@]}"; do
    read -r name url <<<"$entry"
    [[ -s $model_dir/$name.gguf ]] || { echo "downloading $name"; curl -fsSL --retry 3 -o "$model_dir/$name.gguf" "$url"; }
    names+=("$name")
done

# Both engines start from an empty context, warm up once, and time a batch of PROMPT random tokens,
# then GEN single-token steps. Every round runs both engines on every model, in alternating order.
ours() {
    ./mallow-llm bench -m "$model_dir/$1.gguf" --tier gpu -t 1 --pp "$prompt" --tg "$gen" -r "$reps" --json >"$out/mallow-$1-$2.json"
}
theirs() {
    "$llama" -m "$model_dir/$1.gguf" -t 1 -ngl 99 -p "$prompt" -n "$gen" -r "$reps" -o json >"$out/llama-$1-$2.json" 2>"$out/llama-$1.log" \
        || { tail -n 5 "$out/llama-$1.log"; return 1; }
}
for ((r = 1; r <= rounds; r++)); do
    for name in "${names[@]}"; do
        echo "round $r of $rounds: $name"
        if ((r % 2)); then ours "$name" "$r"; theirs "$name" "$r"; else theirs "$name" "$r"; ours "$name" "$r"; fi
    done
done

python3 - "$out" "$commit" "$prompt" "$gen" "$reps" "$rounds" "${names[@]}" <<'PY'
import json, pathlib, re, statistics, sys
out, commit = pathlib.Path(sys.argv[1]), sys.argv[2]
prompt, gen, reps, rounds = map(int, sys.argv[3:7])
name, cap, driver, memory = [x.strip() for x in (out / "gpu.txt").read_text().split(",")]
cpu = re.search(r"model name\s*:\s*(.+)", pathlib.Path("/proc/cpuinfo").read_text())[1]
rows, llama_commit = [], None
for model in sys.argv[7:]:
    s = {(e, k): [] for e in ("mallow", "llama") for k in ("prefill", "decode")}
    for r in range(1, rounds + 1):
        a = json.loads((out / f"mallow-{model}-{r}.json").read_text())
        if a["tier"] != "gpu":
            sys.exit(f"mallow-llm ran on {a['tier']}, not the GPU")
        s["mallow", "prefill"] += a["prefill_tok_s"]["samples"]
        s["mallow", "decode"] += a["decode_tok_s"]["samples"]
        for b in json.loads((out / f"llama-{model}-{r}.json").read_text()):
            if "CUDA" not in b["backends"]:
                sys.exit(f"llama.cpp ran on {b['backends']}, not CUDA")
            llama_commit = b["build_commit"]
            s["llama", "prefill" if b["n_prompt"] else "decode"] += b["samples_ts"]
    if any(len(v) != reps * rounds for v in s.values()):
        sys.exit(f"{model}: some samples are missing")
    rows.append({"model": model, "file": a["name"], "quant": a["quant"], **{f"{e}_{k}_tok_s": v for (e, k), v in s.items()}})
result = {"mallow_llm_commit": commit, "llama_cpp_commit": llama_commit, "gpu": name, "compute_capability": cap,
          "driver": driver, "memory": memory, "cpu": cpu, "prompt_tokens": prompt, "generated_tokens": gen,
          "reps": reps, "rounds": rounds, "results": rows}
(out / "results.json").write_text(json.dumps(result, indent=1) + "\n")

md = [f"# mallow-llm and llama.cpp on {name}", "",
      f"mallow-llm `{commit}`, llama.cpp `{llama_commit}` with CUDA. Compute capability {cap}, driver {driver}, CPU {cpu}.",
      f"Median tokens per second of {reps * rounds} samples in {rounds} interleaved rounds, with the lowest and highest. "
      "Both engines ran on this machine in this session, from an empty context, with every layer on the GPU."]
for kind, what in (("prefill", f"Prefill, one batch of {prompt} tokens"), ("decode", f"Decode, {gen} single-token steps")):
    md += ["", f"## {what}", "", "| Model | Quant | mallow-llm | llama.cpp CUDA | mallow-llm ÷ llama.cpp |", "| --- | --- | ---: | ---: | ---: |"]
    for r in rows:
        a, b = r[f"mallow_{kind}_tok_s"], r[f"llama_{kind}_tok_s"]
        show = lambda v: f"{statistics.median(v):,.0f} ({min(v):,.0f}–{max(v):,.0f})"
        md.append(f"| {r['file']} | {r['quant']} | {show(a)} | {show(b)} | {statistics.median(a) / statistics.median(b):.2f}× |")
(out / "results.md").write_text("\n".join(md) + "\n")
PY
cat "$out/results.md"
