#!/usr/bin/env bash
# Checks everything this skill teaches against a real compiler: skills/mallow/check.sh [MALLOW]
#
#   examples/*.mlw            formatted, and every command in the header comment passes offline
#   ```mlw / ```rust mlw      certified by Lean (or built, for `target ptx`)
#   <!-- rejected: E0341 -->  the code block below it must fail with that code
set -euo pipefail
cd "$(dirname "$0")"
mallow=$(realpath "$(command -v "${1:-mallow}" || echo "${1:-../../target/mallow}")")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fails=0 examples=0 commands=0 blocks=0 rejects=0
fail() { echo "FAIL $*" >&2; fails=$((fails + 1)); }
# Certification must need no external program: PATH is empty and the fallback checker is /bin/false.
offline() { PATH="" MALLOW_CERT_BIN=/bin/false "$mallow" "$@" >"$tmp/log" 2>&1; }

mkdir "$tmp/work"
cp examples/*.mlw "$tmp/work/"
for file in examples/*.mlw; do
    examples=$((examples + 1)) before=$commands
    offline fmt --check "$file" || fail "$file is not formatted"
    while read -r -a cmd; do
        commands=$((commands + 1))
        (cd "$tmp/work" && offline "${cmd[@]}") || { fail "$file: mallow ${cmd[*]}"; cat "$tmp/log" >&2; }
    done < <(sed -nE 's|^// +mallow ([^#]*[^# ]) *(#.*)?$|\1|p' "$file")
    ((commands > before)) || fail "$file names no command"
done

# Writes NAME.good.mlw and NAME.CODE.bad.mlw for every fenced block.
awk -v dir="$tmp" '
    FNR == 1 { base = FILENAME; gsub(/[\/.]/, "_", base); open = 0; code = "" }
    /^<!-- rejected: / { code = $3; next }
    /^```/ && !open { open = 1; kind = $1; file = "/dev/null"
        if (kind == "```mlw" || (kind == "```rust" && $2 == "mlw")) file = sprintf("%s/%s_%03d.good.mlw", dir, base, FNR)
        if (code != "") file = sprintf("%s/%s_%03d.%s.bad.mlw", dir, base, FNR, code)
        code = ""; next }
    /^```/ { open = 0; close(file); next }
    open { print > file }
' SKILL.md references/*.md

shopt -s nullglob
for file in "$tmp"/*.good.mlw; do
    blocks=$((blocks + 1))
    offline check --deny-unsafe --certify-inproc "$file" || { fail "$(basename "$file")"; cat "$tmp/log" >&2; }
done
for file in "$tmp"/*.bad.mlw; do
    rejects=$((rejects + 1))
    code=$(basename "$file" .bad.mlw) code=${code##*.}
    if offline check --deny-unsafe --certify-inproc "$file"; then
        fail "$(basename "$file") was accepted"
    elif ! grep -q "error\[$code\]" "$tmp/log"; then
        fail "$(basename "$file") did not report $code"; cat "$tmp/log" >&2
    fi
done

((fails == 0)) || { echo "skill: $fails failure(s)" >&2; exit 1; }
echo "skill: $examples examples ($commands commands), $blocks certified blocks, $rejects expected rejections"
