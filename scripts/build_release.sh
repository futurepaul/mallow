#!/usr/bin/env bash
# Linux needs the system GMP development package. macOS builds shared GMP
# from pinned upstream source with the Xcode command line tools.
set -euo pipefail
ulimit -c 0
export BLOOD_JOBS=2 BLOOD_CPU=generic LEAN_NUM_THREADS=2 LC_ALL=C

die() { echo "build_release: $*" >&2; exit 1; }
root=$(cd "$(dirname "$0")/.." && pwd)
out=$root/dist
version=v0.2.0
skip_lean=false
while (($#)); do
    case $1 in
        --version|--out-dir)
            [[ -n ${2:-} ]] || die "$1 needs a value"
            if [[ $1 == --version ]]; then version=$2; else out=$2; fi
            shift 2 ;;
        --skip-lean) skip_lean=true; shift ;;
        -h|--help)
            echo "Usage: $0 [--version v0.2.0] [--out-dir DIR] [--skip-lean]"
            exit 0 ;;
        *) die "unknown argument $1" ;;
    esac
done
case $(uname -sm) in
    "Linux x86_64") platform=linux-x86_64 ;;
    "Darwin arm64")
        platform=macos-arm64
        # Match the minimum OS of the pinned Lean toolchain's libuv.
        export MACOSX_DEPLOYMENT_TARGET=15.0 COPYFILE_DISABLE=1 ;;
    *) die "requires a Linux x86-64 or macOS arm64 build host" ;;
esac
[[ $version =~ ^v?[0-9]+\.[0-9]+\.[0-9]+([-+][a-zA-Z0-9._+-]+)?$ ]] || die "invalid version $version"
if ! $skip_lean; then "$root/lean/build_static_lib.sh"; fi
vendor=$root/compiler/vendor
cmp -s "$root/lean/lean-toolchain" "$vendor/lean_toolchain.stamp" ||
    die "compiler/vendor is missing or has a different Lean version. Rebuild without --skip-lean."

name=mallow-$version-$platform
mkdir -p -- "$out"
out=$(realpath -- "$out")
# Keep macOS build paths out of the user's home directory. Clang embeds
# absolute header paths in assertion messages even after stripping.
if [[ $platform == macos-arm64 ]]; then
    tmp=$(mktemp -d /tmp/mallow-release.XXXXXXXX)
else
    tmp=$(mktemp -d "$out/.release.XXXXXXXX")
fi
trap 'rm -rf "$tmp"' EXIT
src=$tmp/compiler
pkg=$tmp/$name
bin=$pkg/bin/mallow
mkdir -p "$src/vendor/lib" "$pkg/bin" "$pkg/skills"

# Isolate both the link inputs and the Blood build from the developer build.
# Omit static GMP on both hosts. Only the release uses shared GMP.
cp -R "$root/compiler/"{package.blood,src,csrc} "$src/"
cp -RL "$vendor/include" "$src/vendor/"
for archive in "$vendor"/lib/*.a; do
    [[ ${archive##*/} == libgmp.a ]] || cp "$archive" "$src/vendor/lib/"
done
lean_prefix=${LEAN_PREFIX:-$(cd "$root/lean" && lean --print-prefix)}
licenses=$pkg/licenses
mkdir -p "$licenses"/{lean,blood}

fetch_verified() {
    curl --fail --silent --show-error --location --retry 2 --proto '=https' "$1" -o "$2"
    local digest
    digest=$(shasum -a 256 < "$2")
    [[ ${digest%% *} == "$3" ]] || die "SHA-256 mismatch for $1"
}

if [[ $platform == linux-x86_64 ]]; then
    # Resolve -lm against Lean's older glibc ABI at link time. The executable
    # still loads the user's libm.so.6, without requiring sqrtf@GLIBC_2.43.
    cp "$lean_prefix/lib/glibc/libm.so" "$src/vendor/lib/"
else
    # Lean ships only libgmp.a. Include matching source for the replaceable
    # shared library, and set its install name before linking Mallow.
    gmp=gmp-6.3.0
    fetch_verified "https://ftp.gnu.org/gnu/gmp/$gmp.tar.xz" "$licenses/$gmp.tar.xz" \
        a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898
    tar -xf "$licenses/$gmp.tar.xz" -C "$tmp"
    (cd "$tmp/$gmp" && ./configure --enable-shared --disable-static --prefix="$tmp/local" && make -j2) \
        > "$tmp/gmp.log" 2>&1 || { tail -50 "$tmp/gmp.log" >&2; die "GMP build failed"; }
    mkdir -p "$pkg/lib"
    dylib=$pkg/lib/libgmp-mallow.10.dylib
    gmp_id=@loader_path/../lib/${dylib##*/}
    cp "$tmp/$gmp/.libs/libgmp.10.dylib" "$dylib"
    install_name_tool -id "$gmp_id" "$dylib"
    codesign --force --sign - "$dylib"
    cp "$dylib" "$src/vendor/lib/libgmp.dylib"
fi

sed -i.bak "s/^priv const MALLOW_VERSION: str = .*/priv const MALLOW_VERSION: str = \"${version#v}\"/" "$src/src/main.blood"
rm "$src/src/main.blood.bak"
(cd "$src" && blood build --release --symbols -o "$bin")

# A shared dependency alone cannot rule out static GMP objects too.
if [[ $platform == linux-x86_64 ]]; then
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
else
    nm -U "$bin" > "$tmp/defined"
    [[ -s $tmp/defined ]] || die "no symbol table to check"
    if grep -E '[[:space:]]_(__gmp|mp[nqzf]_)' "$tmp/defined"; then die "static GMP symbols found"; fi
    nm -u "$bin" > "$tmp/imports"
    grep -q '___gmp' "$tmp/imports" || die "no dynamic GMP imports"
    echo "Before strip: $(stat -f %z "$bin") bytes"
    strip "$bin"
    rm -rf "$bin.dSYM"
    codesign --force --sign - "$bin"
    echo "After strip: $(stat -f %z "$bin") bytes"
    for image in "$bin" "$dylib"; do
        codesign --verify --verbose "$image"
        otool -L "$image" | tee "$tmp/deps"
        awk -v gmp="$gmp_id" '
            NR == 1 { next }
            $1 == gmp { found = 1; next }
            $1 !~ /^\/(usr\/lib|System\/Library)\// { exit 1 }
            END { if (!found) exit 1 }
        ' "$tmp/deps" || die "missing GMP or unexpected Mach-O dependency"
    done
fi
[[ $("$bin" --version) == "mallow ${version#v}" ]] || die "version stamp mismatch"
PATH='' MALLOW_CERT_BIN=/bin/false "$bin" probe-mach

cp "$root/"{LICENSE,THIRD_PARTY.md} "$pkg/"
cp -R "$root/skills/"{mallow,benchmax} "$pkg/skills/"
# Keep Benchmax's offline check self-contained even with a custom --skills-dir.
bench=$pkg/skills/benchmax
for file in examples/{hello_add_bytes.mlw,interop/kernel/add_bytes.mlw,interop/c/main.c}; do
    mkdir -p "$bench/${file%/*}"
    cp "$root/$file" "$bench/$file"
done
sed -i.bak 's|\.\./\.\./examples/|examples/|g' "$bench/check.sh"
# Keep links to the broader repository usable outside a checkout.
sed -i.bak "s|(\\.\\./\\.\\./|(https://github.com/futurepaul/mallow/blob/$version/|g" "$pkg/skills/"*/SKILL.md
sed -i.bak "s|(\\.\\./\\.\\./\\.\\./|(https://github.com/futurepaul/mallow/blob/$version/|g" "$pkg/skills/mallow/references/"*.md

find "$pkg/skills" -name '*.bak' -delete

blood_prefix=${BLOOD_PREFIX:-$(dirname "$(realpath "$(command -v blood)")")}
cp "$lean_prefix/"{LICENSE,LICENSES} "$licenses/lean/"
cp "$blood_prefix/"{LICENSE,THIRD-PARTY-NOTICES.md,UNICODE-LICENSE.txt} "$licenses/blood/"
if [[ $platform == macos-arm64 ]]; then
    cp "$tmp/$gmp/COPYINGv3" "$licenses/GPL-3.txt"
    cp "$tmp/$gmp/COPYING.LESSERv3" "$licenses/LGPL-3.txt"
    cat > "$licenses/GMP.txt" <<'NOTICE'
Mallow uses GNU GMP 6.3.0 under LGPLv3. See LGPL-3.txt and GPL-3.txt.
To rebuild the library, extract gmp-6.3.0.tar.xz and in gmp-6.3.0 run
  export MACOSX_DEPLOYMENT_TARGET=15.0
  ./configure --enable-shared --disable-static
  make -j2
  install_name_tool -id @loader_path/../lib/libgmp-mallow.10.dylib .libs/libgmp.10.dylib
  codesign --force --sign - .libs/libgmp.10.dylib
Replace lib/libgmp-mallow.10.dylib next to the bin directory with this
file or an interface-compatible modified library. No relink is required.
NOTICE
    uv=https://raw.githubusercontent.com/libuv/libuv/v1.53.0
    fetch_verified "$uv/LICENSE" "$licenses/libuv.txt" \
        16de0c32b265cb7d46a6d3bd614f259dd4d693a5e26b3407b04aae8d73041f0c
    fetch_verified "$uv/LICENSE-extra" "$licenses/libuv-extra.txt" \
        262c44bd2cdba037e6d2a82fba15f5800d292bc993a6f5d6b6ea487744d02836
else
    for license in GPL LGPL; do
        file=/usr/share/common-licenses/$license-3
        [[ -f $file ]] || file=/usr/share/licenses/spdx/$license-3.0-only.txt
        cp "$file" "$licenses/$license-3.txt"
    done
    if [[ -f /usr/share/licenses/libuv/LICENSE ]]; then
        cat /usr/share/licenses/libuv/LICENSE{,-extra} > "$licenses/libuv.txt"
    else
        uv_notices=(/usr/share/doc/libuv1*/copyright)
        cp "${uv_notices[0]}" "$licenses/libuv.txt"
    fi
fi
# The pinned Lean runtime includes mimalloc. Use its own copyright line.
grep '^Copyright ' "$vendor/include/lean/mimalloc.h" > "$licenses/mimalloc.txt"
sed -n '/^Permission is hereby granted/,$p' "$root/LICENSE" >> "$licenses/mimalloc.txt"
(blood --version; cat "$vendor/lean_toolchain.stamp") > "$licenses/toolchains.txt"

(
    cd "$tmp"
    if [[ $platform == macos-arm64 ]]; then
        tar --no-xattrs --uid 0 --gid 0 -czf "$name.tar.gz" "$name"
        shasum -a 256 "$name.tar.gz" > SHA256SUMS
    else
        tar --owner=0 --group=0 -czf "$name.tar.gz" "$name"
        sha256sum "$name.tar.gz" > SHA256SUMS
    fi
)
mv "$tmp/$name.tar.gz" "$tmp/SHA256SUMS" "$out/"
echo "Wrote $out/$name.tar.gz and $out/SHA256SUMS"
