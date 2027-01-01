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

[[ $(uname -sm) == "Linux x86_64" ]] ||
    die "Prebuilt Mallow requires Linux x86-64. See https://github.com/futurepaul/mallow for source build instructions."
[[ $version =~ ^v?[0-9]+\.[0-9]+\.[0-9]+([-+][a-zA-Z0-9._+-]+)?$ ]] || die "invalid version $version"
if [[ -z $prefix ]]; then
    [[ -n ${HOME:-} ]] || die "Set HOME or pass --prefix DIR"
    prefix=$HOME/.local
fi
bin_dir=${bin_dir:-$prefix/bin}
share=$prefix/share/mallow
skills_dir=${skills_dir:-$share/skills}
name=mallow-$version-linux-x86_64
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

# Require a checksum for this exact archive. Never follow other paths in a manifest.
(
    cd "$tmp"
    mapfile -t sums < SHA256SUMS
    [[ ${#sums[@]} == 1 && ${sums[0]:64} == "  $archive" ]] || die "unexpected SHA256SUMS for $archive"
    sha256sum --strict -c SHA256SUMS
    tar -xzf "$archive" --no-same-owner
)
pkg=$tmp/$name
bin=$pkg/bin/mallow
load_ok=true
deps=$(ldd "$bin" 2>&1) || load_ok=false
if [[ $deps == *"libgmp.so.10 => not found"* ]]; then
    die "Missing libgmp.so.10. Install libgmp10 (Debian/Ubuntu) or gmp (Fedora/Arch) and try again."
fi
if ! $load_ok || [[ $deps == *"not found"* ]]; then
    die "Cannot load Mallow on this system. $deps"
fi
[[ $("$bin" --version) == "mallow ${version#v}" ]] || die "Mallow failed its version check"

mkdir -p -- "$bin_dir" "$skills_dir" "$share"
cp -R -- "$pkg/skills/"{mallow,benchmax} "$skills_dir/"
cp -R -- "$pkg/"{LICENSE,THIRD_PARTY.md,licenses} "$share/"
install -m 755 -- "$bin" "$bin_dir/mallow"

printf 'Installed Mallow %s in %s\nSkills in %s\n' "${version#v}" "$bin_dir" "$skills_dir"
echo "Mallow uses system GNU GMP under LGPLv3. Licenses are in $share/licenses."
echo "Try these commands"
case :$PATH: in
    *:"$bin_dir":*) ;;
    *) printf '  export PATH=%q:$PATH\n' "$bin_dir" ;;
esac
printf '  mallow --version\n  mallow check --certify-inproc %q\n' "$skills_dir/mallow/examples/simd_add.mlw"
