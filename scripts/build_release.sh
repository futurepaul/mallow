#!/usr/bin/env bash
# Build a Linux x86-64 release. Install the system GMP development package
# (libgmp-dev or gmp) for -lgmp. Keep toolchain license files available.
set -euo pipefail
ulimit -c 0
export BLOOD_JOBS=2 BLOOD_CPU=generic LEAN_NUM_THREADS=2 LC_ALL=C

die() { echo "build_release: $*" >&2; exit 1; }
root=$(cd "$(dirname "$0")/.." && pwd)
out=$root/dist
version=v0.1.0
skip_lean=false
while (($#)); do
    case $1 in
        --version|--out-dir)
            [[ -n ${2:-} ]] || die "$1 needs a value"
            if [[ $1 == --version ]]; then version=$2; else out=$2; fi
            shift 2 ;;
        --skip-lean) skip_lean=true; shift ;;
        -h|--help)
            echo "Usage: $0 [--version v0.1.0] [--out-dir DIR] [--skip-lean]"
            exit 0 ;;
        *) die "unknown argument $1" ;;
    esac
done
[[ $(uname -sm) == "Linux x86_64" ]] || die "requires a Linux x86-64 build host"
[[ $version =~ ^v?[0-9]+\.[0-9]+\.[0-9]+([-+][a-zA-Z0-9._+-]+)?$ ]] || die "invalid version $version"
if ! $skip_lean; then "$root/lean/build_static_lib.sh"; fi
vendor=$root/compiler/vendor
cmp -s "$root/lean/lean-toolchain" "$vendor/lean_toolchain.stamp" ||
    die "compiler/vendor is missing or has a different Lean version. Rebuild without --skip-lean."

name=mallow-$version-linux-x86_64
mkdir -p -- "$out"
out=$(realpath -- "$out")
tmp=$(mktemp -d "$out/.release.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
src=$tmp/compiler
pkg=$tmp/$name
bin=$pkg/bin/mallow
mkdir -p "$src/vendor/lib" "$pkg/bin" "$pkg/skills"

# Isolate both the link inputs and the Blood build from the developer build.
# Keep -lgmp in package.blood so the linker picks up the system shared library.
cp -R "$root/compiler/"{package.blood,src,csrc} "$src/"
cp -RL "$vendor/include" "$src/vendor/"
for archive in "$vendor"/lib/*.a; do
    [[ ${archive##*/} == libgmp.a ]] || cp "$archive" "$src/vendor/lib/"
done
# Resolve -lm against Lean's older glibc ABI at link time. The executable
# still loads the user's libm.so.6, without requiring sqrtf@GLIBC_2.43.
lean_prefix=${LEAN_PREFIX:-$(cd "$root/lean" && lean --print-prefix)}
cp "$lean_prefix/lib/glibc/libm.so" "$src/vendor/lib/"
sed -i "s/^priv const MALLOW_VERSION: str = .*/priv const MALLOW_VERSION: str = \"${version#v}\"/" "$src/src/main.blood"
(cd "$src" && blood build --release --symbols -o "$bin")

# Check definitions before stripping. A DT_NEEDED entry alone cannot rule
# out accidentally including GMP objects from an archive as well.
nm --defined-only "$bin" > "$tmp/defined"
[[ -s $tmp/defined ]] || die "no symbol table to check"
if grep -E '[[:space:]](__gmp|mp[nqzf]_)' "$tmp/defined"; then die "static GMP symbols found"; fi
nm -D --undefined-only "$bin" > "$tmp/imports"
grep -q ' U __gmp' "$tmp/imports" || die "no dynamic GMP imports"
echo "Before strip: $(stat -c %s "$bin") bytes"
strip --strip-all "$bin"
echo "After strip: $(stat -c %s "$bin") bytes"
readelf -d "$bin" > "$tmp/dynamic"
grep -Fq 'Shared library: [libgmp.so.10]' "$tmp/dynamic" || die "missing DT_NEEDED for libgmp.so.10"
ldd "$bin" | tee "$tmp/ldd"
if grep -q 'not found' "$tmp/ldd"; then die "unresolved shared libraries"; fi
readelf --version-info "$bin" | grep -oE 'GLIBC_[0-9.]+' | sort -Vu > "$tmp/glibc"
echo "Highest required glibc symbol version: $(tail -1 "$tmp/glibc")"
if grep -q "(RELR)" "$tmp/dynamic"; then echo "Requires GLIBC_ABI_DT_RELR"; fi
[[ $("$bin" --version) == "mallow ${version#v}" ]] || die "version stamp mismatch"
PATH='' MALLOW_CERT_BIN=/bin/false "$bin" probe-mach

cp "$root/"{LICENSE,THIRD_PARTY.md} "$pkg/"
cp -R "$root/skills/"{mallow,benchmax} "$pkg/skills/"
# Keep Benchmax's offline check self-contained even with a custom --skills-dir.
bench=$pkg/skills/benchmax
(cd "$root" && cp --parents examples/{hello_add_bytes.mlw,interop/kernel/add_bytes.mlw,interop/c/main.c} "$bench/")
sed -i 's|\.\./\.\./examples/|examples/|g' "$bench/check.sh"
# Keep links to the broader repository usable outside a checkout.
sed -i "s|(\\.\\./\\.\\./|(https://github.com/futurepaul/mallow/blob/$version/|g" "$pkg/skills/"*/SKILL.md
sed -i "s|(\\.\\./\\.\\./\\.\\./|(https://github.com/futurepaul/mallow/blob/$version/|g" "$pkg/skills/mallow/references/"*.md

licenses=$pkg/licenses
mkdir -p "$licenses"/{lean,blood}
blood_prefix=${BLOOD_PREFIX:-$(dirname "$(realpath "$(command -v blood)")")}
cp "$lean_prefix/"{LICENSE,LICENSES} "$licenses/lean/"
cp "$blood_prefix/"{LICENSE,THIRD-PARTY-NOTICES.md,UNICODE-LICENSE.txt} "$licenses/blood/"
for license in GPL LGPL; do
    file=/usr/share/common-licenses/$license-3
    [[ -f $file ]] || file=/usr/share/licenses/spdx/$license-3.0-only.txt
    cp "$file" "$licenses/$license-3.txt"
done
# The pinned Lean runtime includes mimalloc. Use its own copyright line.
grep '^Copyright ' "$vendor/include/lean/mimalloc.h" > "$licenses/mimalloc.txt"
sed -n '/^Permission is hereby granted/,$p' "$root/LICENSE" >> "$licenses/mimalloc.txt"
if [[ -f /usr/share/licenses/libuv/LICENSE ]]; then
    cat /usr/share/licenses/libuv/LICENSE{,-extra} > "$licenses/libuv.txt"
else
    uv_notices=(/usr/share/doc/libuv1*/copyright)
    cp "${uv_notices[0]}" "$licenses/libuv.txt"
fi
(blood --version; cat "$vendor/lean_toolchain.stamp") > "$licenses/toolchains.txt"

(cd "$tmp" && tar --owner=0 --group=0 -czf "$name.tar.gz" "$name" &&
    sha256sum "$name.tar.gz" > SHA256SUMS)
mv "$tmp/$name.tar.gz" "$tmp/SHA256SUMS" "$out/"
echo "Wrote $out/$name.tar.gz and $out/SHA256SUMS"
