#!/usr/bin/env bash
# Install a GitHub release or the identical pair of files from a local directory.
set -euo pipefail
export LC_ALL=C
die() { echo "install: $*" >&2; exit 1; }
version=v0.1.0
prefix=
bin_dir=
skills_dir=
from_dir=
while (($#)); do
    case $1 in
        -h|--help)
            cat <<'USAGE'
Usage: install.sh [--version v0.1.0] [--from-dir DIR] [--prefix DIR]
                  [--bin-dir DIR] [--skills-dir DIR]

Defaults to GitHub Releases, $HOME/.local, PREFIX/bin and PREFIX/share/mallow/skills.
For offline installation, put the release tarball and SHA256SUMS in DIR.
On macOS, the bundled GMP library goes in the lib directory beside the bin directory.
USAGE
            exit 0 ;;
        --version|--from-dir|--prefix|--bin-dir|--skills-dir)
            [[ -n ${2:-} ]] || die "$1 needs a value"
            case $1 in
                --version) version=$2 ;;
                --from-dir) from_dir=$2 ;;
                --prefix) prefix=$2 ;;
                --bin-dir) bin_dir=$2 ;;
                --skills-dir) skills_dir=$2 ;;
            esac
            shift 2 ;;
        *) die "unknown argument $1" ;;
    esac
done

case $(uname -sm) in
    "Linux x86_64") platform=linux-x86_64 ;;
    "Darwin arm64") platform=macos-arm64 ;;
    *) die "Prebuilt Mallow requires Linux x86-64 or macOS arm64. See https://github.com/futurepaul/mallow for source build instructions." ;;
esac
[[ $version =~ ^v?[0-9]+\.[0-9]+\.[0-9]+([-+][a-zA-Z0-9._+-]+)?$ ]] || die "invalid version $version"
if [[ -z $prefix ]]; then
    [[ -n ${HOME:-} ]] || die "Set HOME or pass --prefix DIR"
    prefix=$HOME/.local
fi
bin_dir=${bin_dir:-$prefix/bin}
share=$prefix/share/mallow
skills_dir=${skills_dir:-$share/skills}
name=mallow-$version-$platform
archive=$name.tar.gz
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

for file in SHA256SUMS "$archive"; do
    if [[ -n $from_dir ]]; then
        cp -- "$from_dir/$file" "$tmp/$file"
    else
        curl --fail --silent --show-error --location --proto '=https' \
            "https://github.com/futurepaul/mallow/releases/download/$version/$file" -o "$tmp/$file"
    fi
done

(
    cd "$tmp"
    # A release can list both hosts. Reject duplicate or malformed entries
    # and only hash the archive selected for this host.
    expected=$(awk -v name="$archive" -v prefix="mallow-$version-" '
        {
            hash = substr($0, 1, 64)
            file = substr($0, 67)
            if (length(hash) != 64 || hash ~ /[^[:xdigit:]]/ || substr($0, 65, 2) != "  " ||
                (file != prefix "linux-x86_64.tar.gz" && file != prefix "macos-arm64.tar.gz") ||
                seen[file]++) exit 1
            if (file == name) print tolower(hash)
        }
        END { if (!seen[name]) exit 1 }
    ' SHA256SUMS) || die "unexpected SHA256SUMS for $archive"
    if [[ $platform == macos-arm64 ]]; then
        actual=$(shasum -a 256 "$archive")
    else
        actual=$(sha256sum "$archive")
    fi
    [[ ${actual%% *} == "$expected" ]] || die "SHA-256 mismatch for $archive"
    echo "$archive: OK"
    tar --no-same-owner -xzf "$archive"
)
pkg=$tmp/$name
bin=$pkg/bin/mallow
if [[ $platform == linux-x86_64 ]]; then
    load_ok=true
    deps=$(ldd "$bin" 2>&1) || load_ok=false
    if [[ $deps == *"libgmp.so.10 => not found"* ]]; then
        die "Missing libgmp.so.10. Install libgmp10 (Debian/Ubuntu) or gmp (Fedora/Arch) and try again."
    fi
    if ! $load_ok || [[ $deps == *"not found"* ]]; then
        die "Cannot load Mallow on this system. $deps"
    fi
fi
[[ $("$bin" --version) == "mallow ${version#v}" ]] || die "Mallow failed its version check"

mkdir -p -- "$bin_dir" "$skills_dir" "$share"
cp -R -- "$pkg/skills/"{mallow,benchmax} "$skills_dir/"
cp -R -- "$pkg/"{LICENSE,THIRD_PARTY.md,licenses} "$share/"
if [[ $platform == macos-arm64 ]]; then
    # Match @loader_path even when --bin-dir is outside --prefix. The private
    # filename avoids overwriting another program's libgmp.10.dylib.
    mkdir -p -- "$bin_dir/../lib"
    install -m 755 -- "$pkg/lib/libgmp-mallow.10.dylib" "$bin_dir/../lib/libgmp-mallow.10.dylib"
fi
install -m 755 -- "$bin" "$bin_dir/mallow"
[[ $("$bin_dir/mallow" --version) == "mallow ${version#v}" ]] || die "Installed Mallow failed its version check"

printf 'Installed Mallow %s in %s\nSkills in %s\n' "${version#v}" "$bin_dir" "$skills_dir"
if [[ $platform == macos-arm64 ]]; then
    echo "Mallow uses replaceable GNU GMP in $bin_dir/../lib/libgmp-mallow.10.dylib under LGPLv3."
else
    echo "Mallow uses system GNU GMP under LGPLv3."
fi
echo "Licenses are in $share/licenses."
echo "Try these commands"
case :$PATH: in
    *:"$bin_dir":*) ;;
    *) printf '  export PATH=%q:$PATH\n' "$bin_dir" ;;
esac
printf '  mallow --version\n  mallow check --certify-inproc %q\n' "$skills_dir/mallow/examples/simd_add.mlw"
