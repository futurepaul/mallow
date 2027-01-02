#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
if [[ $(uname -m) == arm64 ]]; then
  mkdir -p ~/tmp
  folder=$(mktemp -d ~/tmp/mallow-ieee754.XXXXXXXX)
  flags=()
else
  folder=$(mktemp -d)
  flags=(-mfma -mavx512f)
fi
trap 'rm -rf "$folder"' EXIT
"${BLOOD_CC:-clang}" -x c -O2 -ffp-contract=off "${flags[@]}" - -lm -o "$folder/native" <<< "$SOURCE"
"$folder/native"
