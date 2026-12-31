#!/usr/bin/env bash
# Runs the package guard tests and film_bench.c on a Colab GPU and downloads the results.
#
#   [GPU=L4|A100|H100] [FRAMES=150] benchmarks/colab/run_bloodshot_colab.sh [OUT_DIR]
#
# Uploads committed files only: pkg/{audio,bloom,blur,cinema,search}, benchmarks/bloodshot and
# benchmarks/colab. Spends Colab compute units. See README.md.
set -euo pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
# shellcheck source=lib.sh
source "$HERE/lib.sh"

FRAMES=${FRAMES:-150}
[[ $FRAMES =~ ^[1-9][0-9]{0,3}$ ]] || die "FRAMES must be 1 to 4096"
OUT=${1:-$ROOT/target/colab/bloodshot-$GPU-$(date +%Y%m%d-%H%M%S)}
PATHS=(pkg/audio pkg/bloom pkg/blur pkg/cinema pkg/search benchmarks/bloodshot benchmarks/colab)

colab_begin
mkdir -p "$OUT"
commit=$(git -C "$ROOT" rev-parse --short HEAD)
[[ -z $(git -C "$ROOT" status --porcelain -- "${PATHS[@]}") ]] || say "note: uncommitted changes are not uploaded"
git -C "$ROOT" archive --format=tar.gz -o "$WORK/job.tgz" HEAD "${PATHS[@]}"

colab_job "$WORK/job.tgz" "$OUT/remote.log" bash benchmarks/colab/bloodshot_remote.sh "$commit" "$FRAMES" /content/out
colab_get /content/out/results.json "$OUT/results.json"
colab_get /content/out/results.md "$OUT/results.md"
say "saved to $OUT"
cat "$OUT/results.md"
