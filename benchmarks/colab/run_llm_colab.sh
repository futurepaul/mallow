#!/usr/bin/env bash
# Runs mallow-llm against llama.cpp CUDA on one Colab GPU and downloads the prefill and decode tables.
#
#   MALLOW_LLM=../mallow-llm [GPU=L4|A100|H100] [ROUNDS=3] [REPS=5] benchmarks/colab/run_llm_colab.sh [OUT_DIR]
#
# Uploads code to Google: the C host sources, certified kernel objects and PTX of your mallow-llm
# checkout, at LLM_REF (default HEAD). Not the .mlw sources. Spends Colab compute units. See README.md.
set -euo pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
# shellcheck source=lib.sh
source "$HERE/lib.sh"

MALLOW_LLM=${MALLOW_LLM:-$ROOT/../mallow-llm}
MALLOW=${MALLOW:-$(command -v mallow || echo "$ROOT/target/mallow")}
LLM_REF=${LLM_REF:-HEAD}
LLAMA_COMMIT=${LLAMA_COMMIT:-d2b107c85f86c8d1c287da126690b0e99f4fad22}
ROUNDS=${ROUNDS:-3} REPS=${REPS:-5} PROMPT=${PROMPT:-512} GEN=${GEN:-128}
OUT=${1:-$ROOT/target/colab/llm-$GPU-$(date +%Y%m%d-%H%M%S)}
for n in ROUNDS REPS PROMPT GEN; do [[ ${!n} =~ ^[1-9][0-9]*$ ]] || die "$n must be a positive whole number"; done
[[ $LLAMA_COMMIT =~ ^[0-9a-f]{40}$ ]] || die "LLAMA_COMMIT must be a full commit hash"
git -C "$MALLOW_LLM" rev-parse --git-dir >/dev/null 2>&1 || die "no mallow-llm checkout at $MALLOW_LLM. Set MALLOW_LLM"
[[ -x $MALLOW ]] || die "no Mallow compiler at $MALLOW. Set MALLOW"

colab_begin
mkdir -p "$OUT"
commit=$(git -C "$MALLOW_LLM" rev-parse --short "$LLM_REF^{commit}")
say "certifying the mallow-llm $commit kernels here, in Lean"
mkdir "$WORK/llm" "$WORK/tmp" "$WORK/job"
git -C "$MALLOW_LLM" archive "$commit" | tar -x -C "$WORK/llm"
make -s -C "$WORK/llm" -j"${JOBS:-4}" MALLOW="$(realpath "$MALLOW")" TMPDIR="$WORK/tmp" build/libmlm.a >"$OUT/kernels.log" 2>&1 \
    || { grep -m 3 "error" "$OUT/kernels.log" >&2; die "the kernels did not build. See $OUT/kernels.log"; }
# The host is compiled again on Colab, because its glibc may be older than yours.
(cd "$WORK/llm" && find src/host src/gpu -maxdepth 1 -name '*.[ch]' -print0 && find build/kernels -name '*.o' -print0 \
    && printf 'build/mlm_ptx.h\0') | tar -c -C "$WORK/llm" --null -T - | tar -x -C "$WORK/job"
cp "$HERE/llm_remote.sh" "$WORK/job/"
tar -czf "$WORK/job.tgz" -C "$WORK/job" .
say "uploading $(du -h "$WORK/job.tgz" | cut -f1): $(find "$WORK/job" -name '*.o' | wc -l) kernel objects, the PTX and the C host"

colab_job "$WORK/job.tgz" "$OUT/remote.log" \
    bash llm_remote.sh "$commit" "$LLAMA_COMMIT" "$PROMPT" "$GEN" "$REPS" "$ROUNDS" /content/out
colab_get /content/out/results.json "$OUT/results.json"
colab_get /content/out/results.md "$OUT/results.md"
say "saved to $OUT"
cat "$OUT/results.md"
