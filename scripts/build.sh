#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
out=
case $# in
    0) out="$root/target/mallow" ;;
    1) out=$1 ;;
    2) if [[ $1 == -o ]]; then out=$2; fi ;;
esac
if [[ -z $out || $out == -* ]]; then
    echo "usage: $0 [-o OUTPUT]" >&2
    exit 2
fi
[[ $out == /* ]] || out="$PWD/$out"
export BLOOD_JOBS=2 LEAN_NUM_THREADS=2
"$root/lean/build_static_lib.sh"
mkdir -p "$(dirname "$out")"
cd "$root/compiler"
blood build --release -o "$out"
