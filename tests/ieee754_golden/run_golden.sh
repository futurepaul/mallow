#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
export LEAN_NUM_THREADS=2 BLOOD_JOBS=2 CUDA_CACHE_DISABLE=1
cd "$(dirname "$0")"
(cd ../../lean && lake build mw-ieee754-eval)
python3 golden.py "$@"
