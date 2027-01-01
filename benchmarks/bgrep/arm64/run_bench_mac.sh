#!/usr/bin/env bash
# End-to-end reproducible Apple Silicon (macOS arm64) benchmark suite for
# Lean-certified ARM64 NEON Mallow-accelerated bgrep:
#   1. Lean certification + Mach-O emit + independent `mallow verify`
#   2. "Fail Publicly Once" E0341 tail-overread refusal receipt
#   3. Leading & trailing PROT_NONE guard-page harness (16 KiB macOS pages)
#   4. Clean stock bgrep vs SAME bgrep + surgical Mallow NEON kernels (preserving MALLOW_BGREP=0)
#   5. Official Blood log50m.txt (SHA-256 verified) + 10,000-file tree/ parity & 31-run paired race
#
# Usage:
#   BLOOD_SRC=/path/to/blood-0.0.28 [BLOOD=blood] [MALLOW=mallow] [RG=rg] [RUNS=31] ./run_bench_mac.sh
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BLOOD_SRC="${BLOOD_SRC:?Set BLOOD_SRC to a clean Blood 0.0.28+ checkout (never modified)}"
BLOOD="${BLOOD:-$(command -v blood)}"
MALLOW="${MALLOW:-$(command -v mallow || true)}"
RG="${RG:-$(command -v rg || true)}"
GREP_BIN="${GREP_BIN:-/usr/bin/grep}"
RUNS="${RUNS:-31}"
KEEP_WORKDIR="${KEEP_WORKDIR:-0}"

WORKDIR="${WORKDIR:-$(mktemp -d "${TMPDIR:-/tmp}/mallow-bgrep-arm64.XXXXXX")}"
cleanup() {
    if [ "$KEEP_WORKDIR" != "1" ]; then
        rm -rf "$WORKDIR"
    else
        echo "Kept staging dir: $WORKDIR"
    fi
}
trap cleanup EXIT

if [ -z "$MALLOW" ]; then
    echo "MALLOW not found in PATH; installing mallow v0.1.0 into $WORKDIR/mallow ..."
    curl -fsSL https://raw.githubusercontent.com/futurepaul/mallow/v0.1.0/scripts/install.sh \
        | bash -s -- --version v0.1.0 --prefix "$WORKDIR/mallow"
    MALLOW="$WORKDIR/mallow/bin/mallow"
fi

echo "=== 1. Environment ==="
echo "WORKDIR=$WORKDIR"
echo "MALLOW=$MALLOW ($("$MALLOW" --version 2>&1 | head -n 1))"
echo "BLOOD=$BLOOD ($("$BLOOD" --version 2>&1 | head -n 1))"
if [ -n "$RG" ] && [ -x "$RG" ]; then
    echo "RG=$RG ($("$RG" --version | head -n 1))"
else
    echo "RG=not installed (benchmarking stock bgrep vs Mallow-NEON bgrep vs $GREP_BIN)"
    RG=""
fi
echo "GREP=$GREP_BIN ($("$GREP_BIN" --version 2>&1 | head -n 1))"
sw_vers 2>/dev/null || true
uname -srm
sysctl -n machdep.cpu.brand_string hw.ncpu hw.perflevel0.physicalcpu hw.perflevel1.physicalcpu hw.memsize hw.pagesize 2>/dev/null || true

echo ""
echo "=== 2. Lean Certification, ARM64 Mach-O Build, and Independent Artifact Verification ==="
"$MALLOW" build --target arm64 --deny-unsafe --require-tv-all --emit macho \
    --tv-report --assumptions -o "$WORKDIR/bgrep_arm64.o" "$SCRIPT_DIR/bgrep_arm64.mlw"
"$MALLOW" verify "$WORKDIR/bgrep_arm64.o" --against "$SCRIPT_DIR/bgrep_arm64.mlw"
shasum -a 256 "$WORKDIR/bgrep_arm64.o"

echo ""
echo "=== 3. Fail Publicly Once Receipt (loosen 16-byte tail guard -> E0341) ==="
cp "$SCRIPT_DIR/bgrep_arm64.mlw" "$WORKDIR/broken_tail.mlw"
python3 - "$WORKDIR/broken_tail.mlw" <<'PY'
import sys
p = sys.argv[1]
s = open(p).read()
old = """  if hay.len >= 16 {
    lease last16: u64 = hay.len - 16;
    while i <= last16 {"""
new = """  if hay.len >= 1 {
    lease last16: u64 = hay.len - 1;
    while i <= last16 {"""
assert old in s, "Expected 16-byte tail guard pattern not found"
open(p, "w").write(s.replace(old, new, 1))
PY
rm -f "$WORKDIR/broken_tail.o"
set +e
"$MALLOW" build --target arm64 --deny-unsafe --emit macho -o "$WORKDIR/broken_tail.o" "$WORKDIR/broken_tail.mlw" 2>&1
FAIL_RC=$?
set -e
echo "broken_tail exit_code=$FAIL_RC"
if [ "$FAIL_RC" -eq 0 ] || [ -e "$WORKDIR/broken_tail.o" ]; then
    echo "ERROR: expected nonzero exit and absent object file!" >&2
    exit 1
fi
echo "CONFIRMED: nonzero exit ($FAIL_RC) and absent object file."

echo ""
echo "=== 4. Leading & Trailing PROT_NONE Guard-Page Verification ==="
clang -O3 -Wall -Wextra \
    "$SCRIPT_DIR/guard_test_arm64.c" \
    "$SCRIPT_DIR/bgrep_arm64_dispatch.c" \
    "$WORKDIR/bgrep_arm64.o" \
    -o "$WORKDIR/guard_test_arm64"
"$WORKDIR/guard_test_arm64"

echo ""
echo "=== 5. Stage Clean Copy of Blood & Build Unmodified Stock bgrep ==="
mkdir -p "$WORKDIR/blood-stock" "$WORKDIR/blood-mallow"
for dst in "$WORKDIR/blood-stock" "$WORKDIR/blood-mallow"; do
    cp -a "$BLOOD_SRC/std" "$BLOOD_SRC/pkg" "$BLOOD_SRC/apps" \
          "$BLOOD_SRC/package.blood" "$BLOOD_SRC/blood-lint.json" "$dst/"
    printf 'Workspace {\n    members: ["std", "pkg/regex", "pkg/walk", "pkg/git/**", "pkg/verify", "apps/bgrep"]\n}\n' > "$dst/workspace.blood"
done
(cd "$WORKDIR/blood-stock" && "$BLOOD" build apps/bgrep/main.blood --release -o "$WORKDIR/bgrep-stock")

echo ""
echo "=== 6. Apply Minimal ARM64 Patch & Build Mallow-NEON bgrep ==="
(cd "$WORKDIR/blood-mallow" && patch -p1 < "$SCRIPT_DIR/bgrep_arm64.patch")
mkdir -p "$WORKDIR/blood-mallow/apps/bgrep/mallow"
cp "$SCRIPT_DIR/bgrep_arm64_dispatch.c" "$WORKDIR/blood-mallow/apps/bgrep/mallow/"
ar rcs "$WORKDIR/blood-mallow/apps/bgrep/mallow/libbgrep_arm64.a" "$WORKDIR/bgrep_arm64.o"
(cd "$WORKDIR/blood-mallow" && "$BLOOD" build apps/bgrep/main.blood --release -o "$WORKDIR/bgrep-mallow")
otool -L "$WORKDIR/bgrep-stock"
otool -L "$WORKDIR/bgrep-mallow"

echo ""
echo "=== 7. Generate Official Blood bench/README.md Corpus (log50m.txt + 10k tree/) ==="
cat > "$WORKDIR/gen_corpus.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

static uint64_t next_lcg(uint64_t *s1, uint64_t *s2) {
    *s1 = (*s1 * 251ULL + 11ULL) % 32749ULL;
    *s2 = (*s2 * 241ULL + 7ULL) % 32719ULL;
    return (*s1) * 32719ULL + (*s2);
}

int main(int argc, char **argv) {
    if (argc < 2) return 1;
    const char *root = argv[1];
    char path[4096];
    mkdir(root, 0755);

    /* log50m.txt: byte-for-byte match to Blood apps/bdev/bench/cli/corpus.blood */
    snprintf(path, sizeof(path), "%s/log50m.txt", root);
    FILE *f = fopen(path, "wb");
    if (!f) return 1;
    static char buf[1 << 20];
    setvbuf(f, buf, _IOFBF, sizeof(buf));
    const char *words[] = {"alpha","beta","gamma","delta","epsilon","zeta","eta","theta","iota","kappa","lambda","mu"};
    uint64_t s1 = 7ULL, s2 = 11ULL;
    for (uint64_t i = 0; i < 500000ULL; ++i) {
        uint64_t r = next_lcg(&s1, &s2);
        uint64_t m = r % 20ULL;
        const char *lvl = (m == 0) ? "ERROR" : (m == 1) ? "WARN" : (m == 2) ? "DEBUG" : "INFO";
        fprintf(f, "2026-12-10T12:%02llu:%02lluZ level=%s svc=svc-%02llu host=node-%03llu req=%07llu ms=%03llu trace=%08llx msg=%s%s\n",
                (unsigned long long)((i / 60ULL) % 60ULL),
                (unsigned long long)(i % 60ULL),
                lvl,
                (unsigned long long)(r % 32ULL),
                (unsigned long long)(r % 128ULL),
                (unsigned long long)(i % 10000000ULL),
                (unsigned long long)(r % 900ULL + 1ULL),
                (unsigned long long)r,
                words[r % 12ULL],
                (i % 997ULL == 0) ? " NEEDLE_A" : "");
    }
    fclose(f);

    /* tree/: 100 dirs x 100 files = 10,000 files, every 37th holds NEEDLE_A */
    char tdir[4096];
    snprintf(tdir, sizeof(tdir), "%s/tree", root);
    mkdir(tdir, 0755);
    const char *exts[] = {"log", "txt", "blood", "json"};
    uint64_t idx = 0;
    for (int d = 0; d < 100; ++d) {
        char dpath[4096];
        snprintf(dpath, sizeof(dpath), "%s/d%02d", tdir, d);
        mkdir(dpath, 0755);
        for (int k = 0; k < 100; ++k) {
            snprintf(path, sizeof(path), "%s/f%02d.%s", dpath, k, exts[(d + k) & 3]);
            FILE *tf = fopen(path, "wb");
            if (!tf) return 1;
            if (idx % 37 == 0) {
                fprintf(tf, "entry %llu dir=%d file=%d NEEDLE_A\n", (unsigned long long)idx, d, k);
            } else {
                fprintf(tf, "entry %llu dir=%d file=%d payload\n", (unsigned long long)idx, d, k);
            }
            fclose(tf);
            idx++;
        }
    }
    return 0;
}
EOF
clang -O3 "$WORKDIR/gen_corpus.c" -o "$WORKDIR/gen_corpus"
"$WORKDIR/gen_corpus" "$WORKDIR/corpus"
GOT_SHA="$(shasum -a 256 "$WORKDIR/corpus/log50m.txt" | awk '{print $1}')"
echo "log50m.txt sha256=$GOT_SHA"
if [ "$GOT_SHA" != "5cd8bb327d8124c941add4ff761722957628528ea7ac02b142b62b2ff62663a4" ]; then
    echo "ERROR: log50m.txt SHA-256 mismatch!" >&2
    exit 1
fi

echo ""
echo "=== 8. Parity & Paired Interleaved Benchmark ($RUNS randomized runs, BGREP_NO_CACHE=1) ==="
python3 - "$WORKDIR" "$RG" "$GREP_BIN" "$RUNS" <<'PY'
import os, sys, time, random, statistics, subprocess, tempfile

WDIR, RG, GREP, N = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
STOCK = os.path.join(WDIR, "bgrep-stock")
MALLOW = os.path.join(WDIR, "bgrep-mallow")
LOG = os.path.join(WDIR, "corpus", "log50m.txt")
TREE = os.path.join(WDIR, "corpus", "tree")
env_base = dict(os.environ, BGREP_NO_CACHE="1", LC_ALL="C")

def run_full(cmd, e=env_base):
    p = subprocess.run(cmd, env=e, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    return p.returncode, p.stdout

def run_wait4(cmd, e=env_base):
    t0 = time.perf_counter()
    pid = os.posix_spawnp(
        cmd[0], cmd, e,
        file_actions=[
            (os.POSIX_SPAWN_OPEN, 1, "/dev/null", os.O_WRONLY, 0),
            (os.POSIX_SPAWN_OPEN, 2, "/dev/null", os.O_WRONLY, 0),
        ],
    )
    _, _, ru = os.wait4(pid, 0)
    return (time.perf_counter() - t0) * 1000.0, (ru.ru_utime + ru.ru_stime) * 1000.0

def paired_boot_ci(a, b, B=5000, seed=42):
    rng = random.Random(seed)
    n = len(a)
    ratios = []
    for _ in range(B):
        idx = [rng.randrange(n) for _ in range(n)]
        ratios.append(statistics.median(a[i] for i in idx) / statistics.median(b[i] for i in idx))
    ratios.sort()
    return ratios[int(0.025 * B)], ratios[int(0.975 * B)]

# Edge-case parity across 0, 1, 15, 16, 17, 63, 64, 65, 129, 132 B tails and all modes
with tempfile.TemporaryDirectory() as td:
    edges = [
        ("len_0.txt", b""),
        ("len_1_miss.txt", b"a"),
        ("len_1_hit.txt", b"Z"),
        ("len_15_tail.txt", b"a" * 10 + b"ERROR"),
        ("len_16_tail.txt", b"a" * 11 + b"ERROR"),
        ("len_17_tail.txt", b"a" * 12 + b"ERROR"),
        ("len_63_tail.txt", b"a" * 55 + b"NEEDLE_A"),
        ("len_64_tail.txt", b"a" * 56 + b"NEEDLE_A"),
        ("len_65_tail.txt", b"a" * 57 + b"NEEDLE_A"),
        ("len_129_tail.txt", b"a" * 119 + b"2026-12-10"),
        ("len_132_m4.txt", b"x" * 128 + b"INFO"),
        ("dense_multi.txt", b"INFO INFO INFO\nERROR ERROR\n2026-12-10 2026-12-10\nZ\nZ\nZZZ\nno\nZ"),
        ("prefix_break.txt", b"2026-12-10 a\n2026-12-10 b\nno-prefix 2026-12-10\n2026-12-10"),
    ]
    for fn, data in edges:
        with open(os.path.join(td, fn), "wb") as f:
            f.write(data)
    cases = 0
    for q in ["ERROR", "INFO", "NEEDLE_A", "2026-12-10", "QQQ_ABSENT_98765_MALLOW", "Z"]:
        for fn, _ in edges:
            fp = os.path.join(td, fn)
            args = ["--no-config", "-j1", "-c", q, fp]
            rs = run_full([STOCK] + args)
            rr = run_full([RG] + args) if RG else rs
            for e_test in [
                env_base,
                dict(env_base, MALLOW_CPU_TIER="neon"),
                dict(env_base, MALLOW_BGREP="0"),
                dict(env_base, MALLOW_CPU_TIER="scalar"),
            ]:
                rm = run_full([MALLOW] + args, e_test)
                assert rs == rm == rr, f"Edge parity failure: {fn} {q}: {rs} vs {rm} vs {rr}"
            cases += 1
print(f"EDGE-CASE PARITY: PASS ({cases} cases x 4 modes = {cases * 4} checks, 0 bytes different)")

spotlights = [
    ("log_count_1t (ERROR)",      ["--no-config", "-j1", "-c", "ERROR", LOG],                   ["-F", "-c", "ERROR", LOG]),
    ("log_rare_1t (NEEDLE_A)",    ["--no-config", "-j1", "-c", "NEEDLE_A", LOG],                ["-F", "-c", "NEEDLE_A", LOG]),
    ("log_absent_1t (ABSENT)",    ["--no-config", "-j1", "-c", "QQQ_ABSENT_98765_MALLOW", LOG], ["-F", "-c", "QQQ_ABSENT_98765_MALLOW", LOG]),
    ("log_common_1t (INFO)",      ["--no-config", "-j1", "-c", "INFO", LOG],                    ["-F", "-c", "INFO", LOG]),
    ("log_dense_1t (2026-12-10)", ["--no-config", "-j1", "-c", "2026-12-10", LOG],              ["-F", "-c", "2026-12-10", LOG]),
]
extras = [
    ("tree_count_1t (10k)",       ["--no-config", "-j1", "-c", "NEEDLE_A", TREE]),
    ("tree_count_mt (10k)",       ["--no-config", "-c", "NEEDLE_A", TREE]),
    ("log_regex_1t (ERR|WARN)",   ["--no-config", "-j1", "-c", "ERROR|WARN", LOG]),
]

for name, args, gargs in spotlights:
    rs = run_full([STOCK] + args)
    rm = run_full([MALLOW] + args)
    r0 = run_full([MALLOW] + args, dict(env_base, MALLOW_BGREP="0"))
    rr = run_full([RG] + args) if RG else rs
    rgp = run_full([GREP] + gargs)
    assert rs == rm == r0 == rr, f"Parity mismatch on {name}"
    exp_cnt = rs[1].decode().strip() or "0"
    assert rgp[1].decode().strip() == exp_cnt, f"grep mismatch on {name}: {rgp} vs {exp_cnt}"

for name, args in extras:
    rs = run_full([STOCK] + args)
    rm = run_full([MALLOW] + args)
    r0 = run_full([MALLOW] + args, dict(env_base, MALLOW_BGREP="0"))
    rr = run_full([RG] + args) if RG else rs
    if "tree_" in name:
        assert rs[0] == rm[0] == r0[0] == rr[0]
        assert sorted(rs[1].splitlines()) == sorted(rm[1].splitlines()) == sorted(r0[1].splitlines()) == sorted(rr[1].splitlines())
    else:
        assert rs == rm == r0 == rr, f"Parity mismatch on {name}"
print("WORKLOAD PARITY: PASS (8/8 workloads, 0 bytes different)\n")

rng = random.Random(202799)
if RG:
    print(f"{'Workload':<26} | {'Stock':>6} {'Mallow':>6} {'rg':>6} {'grep':>7} | {'vs Stock (95% CI)':^22} | {'vs rg (95% CI)':^22} | {'vs grep':>7} | {'CPU S/M':>7}")
    print("-" * 126)
else:
    print(f"{'Workload':<26} | {'Stock':>6} {'Mallow':>6} {'grep':>7} | {'vs Stock (95% CI)':^22} | {'vs grep':>7} | {'CPU S/M':>7}")
    print("-" * 92)

for name, args, gargs in spotlights:
    cmds = [("s", [STOCK] + args), ("m", [MALLOW] + args), ("g", [GREP] + gargs)]
    if RG:
        cmds.append(("r", [RG] + args))
    for _ in range(3):
        for _, c in cmds:
            run_wait4(c)
    W = {k: [] for k, _ in cmds}
    C = {k: [] for k, _ in cmds}
    for _ in range(N):
        order = list(cmds)
        rng.shuffle(order)
        for tag, c in order:
            w, cp = run_wait4(c)
            W[tag].append(w)
            C[tag].append(cp)
    ws, wm, wg = statistics.median(W["s"]), statistics.median(W["m"]), statistics.median(W["g"])
    cs, cm = statistics.median(C["s"]), statistics.median(C["m"])
    ls, hs = paired_boot_ci(W["s"], W["m"])
    if RG:
        wr = statistics.median(W["r"])
        lr, hr = paired_boot_ci(W["r"], W["m"])
        print(f"{name:<26} | {ws:6.2f} {wm:6.2f} {wr:6.2f} {wg:7.2f} | {ws/wm:5.2f}x [{ls:4.2f}, {hs:4.2f}] | {wr/wm:5.2f}x [{lr:4.2f}, {hr:4.2f}] | {wg/wm:6.1f}x | {cs/cm:6.2f}x", flush=True)
    else:
        print(f"{name:<26} | {ws:6.2f} {wm:6.2f} {wg:7.2f} | {ws/wm:5.2f}x [{ls:4.2f}, {hs:4.2f}] | {wg/wm:6.1f}x | {cs/cm:6.2f}x", flush=True)

print("")
if RG:
    print(f"{'Control Workload':<26} | {'Stock':>6} {'Mallow':>6} {'rg':>6} | {'vs Stock (95% CI)':^22} | {'vs rg (95% CI)':^22} | {'CPU S/M':>7}")
    print("-" * 107)
else:
    print(f"{'Control Workload':<26} | {'Stock':>6} {'Mallow':>6} | {'vs Stock (95% CI)':^22} | {'CPU S/M':>7}")
    print("-" * 74)

for name, args in extras:
    cmds = [("s", [STOCK] + args), ("m", [MALLOW] + args)]
    if RG:
        cmds.append(("r", [RG] + args))
    for _ in range(3):
        for _, c in cmds:
            run_wait4(c)
    W = {k: [] for k, _ in cmds}
    C = {k: [] for k, _ in cmds}
    for _ in range(N):
        order = list(cmds)
        rng.shuffle(order)
        for tag, c in order:
            w, cp = run_wait4(c)
            W[tag].append(w)
            C[tag].append(cp)
    ws, wm = statistics.median(W["s"]), statistics.median(W["m"])
    cs, cm = statistics.median(C["s"]), statistics.median(C["m"])
    ls, hs = paired_boot_ci(W["s"], W["m"])
    if RG:
        wr = statistics.median(W["r"])
        lr, hr = paired_boot_ci(W["r"], W["m"])
        print(f"{name:<26} | {ws:6.2f} {wm:6.2f} {wr:6.2f} | {ws/wm:5.2f}x [{ls:4.2f}, {hs:4.2f}] | {wr/wm:5.2f}x [{lr:4.2f}, {hr:4.2f}] | {cs/cm:6.2f}x", flush=True)
    else:
        print(f"{name:<26} | {ws:6.2f} {wm:6.2f} | {ws/wm:5.2f}x [{ls:4.2f}, {hs:4.2f}] | {cs/cm:6.2f}x", flush=True)
PY
