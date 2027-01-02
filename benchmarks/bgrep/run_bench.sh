#!/usr/bin/env bash
# End-to-end reproducible benchmark suite for Lean-certified Mallow-accelerated bgrep:
#   Part A: Unmodified stock bgrep vs SAME bgrep (+ surgical Mallow loop) vs optional kgrep vs stock rg
#   Part B: Resident-VRAM ("DO NOT EVICT") GPU escalation inside the same bgrep binary
#
# Usage:
#   BLOOD_SRC=/path/to/blood-0.0.28 [BLOOD=blood] [MALLOW=mallow] [RG=rg] [KGREP_BIN=/path/to/kgrep] [RUNS=31] ./run_bench.sh
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BLOOD_SRC="${BLOOD_SRC:?Set BLOOD_SRC to a clean Blood 0.0.28+ checkout (never modified)}"
BLOOD="${BLOOD:-$(command -v blood)}"
MALLOW="${MALLOW:-$(command -v mallow)}"
RG="${RG:-$(command -v rg)}"
KGREP_BIN="${KGREP_BIN:-$(command -v kgrep 2>/dev/null || true)}"
RUNS="${RUNS:-31}"
SKIP_GPU="${SKIP_GPU:-0}"
KEEP_WORKDIR="${KEEP_WORKDIR:-0}"

WORKDIR="${WORKDIR:-$(mktemp -d "${TMPDIR:-/tmp}/mallow-bgrep-bench.XXXXXX")}"
cleanup() {
    if [ "$KEEP_WORKDIR" != "1" ]; then
        rm -rf "$WORKDIR"
    else
        echo "Kept staging dir: $WORKDIR"
    fi
}
trap cleanup EXIT

echo "=== 1. Environment ==="
echo "WORKDIR=$WORKDIR"
echo "BLOOD=$BLOOD ($("$BLOOD" --version 2>&1 | head -n 1))"
echo "RG=$RG ($("$RG" --version | head -n 1))"
if [ -n "$KGREP_BIN" ] && [ -x "$KGREP_BIN" ]; then
    echo "KGREP_BIN=$KGREP_BIN ($("$KGREP_BIN" --version 2>&1 | head -n 1))"
else
    KGREP_BIN=""
    echo "KGREP_BIN=<not found; running 3-way race>"
fi
uname -srm
lscpu | grep -E "Model name|Core\(s\)|Thread\(s\)|L3 cache" || true
nvidia-smi --query-gpu=name,driver_version,memory.total --format=csv,noheader 2>/dev/null || echo "GPU: none"

echo ""
echo "=== 2. Lean Certification, Build, and Independent Artifact Verification ==="
IOURING_DIR="$(cd "$SCRIPT_DIR/../../pkg/iouring" && pwd)"
for tier in avx512 avx2 base; do
    src="$SCRIPT_DIR/bgrep_${tier}.mlw"
    obj="$WORKDIR/bgrep_${tier}.o"
    "$MALLOW" fmt --check "$src"
    "$MALLOW" check --deny-unsafe --certify-inproc --tv-report --assumptions "$src"
    "$MALLOW" build --deny-unsafe --require-tv-all --emit elf -o "$obj" "$src"
    "$MALLOW" verify "$obj" --against "$src"
done

"$MALLOW" fmt --check "$IOURING_DIR/src/ring_ops.mlw"
"$MALLOW" check --deny-unsafe --certify-inproc --tv-report --assumptions "$IOURING_DIR/src/ring_ops.mlw"
"$MALLOW" build --deny-unsafe --require-tv-all --emit elf -o "$WORKDIR/ring_ops.o" "$IOURING_DIR/src/ring_ops.mlw"
"$MALLOW" verify "$WORKDIR/ring_ops.o" --against "$IOURING_DIR/src/ring_ops.mlw"

"$MALLOW" fmt --check "$IOURING_DIR/edge/linux_iouring_syscalls.mlw"
"$MALLOW" check --assumptions "$IOURING_DIR/edge/linux_iouring_syscalls.mlw"
"$MALLOW" build --allow-unsafe --emit elf -o "$WORKDIR/linux_iouring_syscalls.o" "$IOURING_DIR/edge/linux_iouring_syscalls.mlw"

"$MALLOW" fmt --check "$SCRIPT_DIR/bgrep_ptx.mlw"
"$MALLOW" check --deny-unsafe --target ptx --certify-inproc --require-ptx-race-static --require-tv-all --assumptions "$SCRIPT_DIR/bgrep_ptx.mlw"
"$MALLOW" build --deny-unsafe --target ptx --require-ptx-race-static --require-tv-all --emit ptx -o "$WORKDIR/bgrep_ptx.ptx" "$SCRIPT_DIR/bgrep_ptx.mlw"
"$MALLOW" verify "$WORKDIR/bgrep_ptx.ptx" --against "$SCRIPT_DIR/bgrep_ptx.mlw" --target ptx --require-tv-all

echo ""
echo "=== 3. Fail Publicly Once Receipt (strip {km} {z} from masked tail load) ==="
cp "$SCRIPT_DIR/bgrep_avx512.mlw" "$WORKDIR/broken_tail.mlw"
sed -i 's/vmovdqu8 z0 {km} {z}, \[hay.ptr + i\];/vmovdqu8 z0, [hay.ptr + i];/' "$WORKDIR/broken_tail.mlw"
rm -f "$WORKDIR/broken_tail.o"
set +e
"$MALLOW" build --deny-unsafe --emit elf -o "$WORKDIR/broken_tail.o" "$WORKDIR/broken_tail.mlw"
FAIL_RC=$?
set -e
echo "broken_tail exit_code=$FAIL_RC"
if [ "$FAIL_RC" -eq 0 ] || [ -e "$WORKDIR/broken_tail.o" ]; then
    echo "ERROR: expected nonzero exit and absent object file!" >&2
    exit 1
fi
echo "CONFIRMED: nonzero exit ($FAIL_RC) and absent object file."

echo ""
echo "=== 4. Stage Clean Copy of Blood & Build Unmodified Stock bgrep ==="
cp -a "$BLOOD_SRC/std" "$BLOOD_SRC/pkg" "$BLOOD_SRC/apps" "$BLOOD_SRC/package.blood" "$BLOOD_SRC/blood-lint.json" "$WORKDIR/"
printf 'Workspace {\n    members: ["std", "pkg/**", "apps/*"]\n}\n' > "$WORKDIR/workspace.blood"
(cd "$WORKDIR" && "$BLOOD" build apps/bgrep --release -o "$WORKDIR/bgrep-stock")

echo ""
echo "=== 5. Apply Minimal Patch & Build Mallow-Accelerated bgrep ==="
(cd "$WORKDIR" && patch -p1 < "$SCRIPT_DIR/bgrep_mallow.patch")
mkdir -p "$WORKDIR/apps/bgrep/mallow"
cp "$SCRIPT_DIR/bgrep_mallow_dispatch.c" "$SCRIPT_DIR/bgrep_iouring_walk.c" "$SCRIPT_DIR/bgrep_gpu_dispatch.c" "$WORKDIR/apps/bgrep/mallow/"
python3 - "$WORKDIR/bgrep_ptx.ptx" "$WORKDIR/apps/bgrep/mallow/bgrep_ptx_embed.h" <<'PY'
import sys
ptx = open(sys.argv[1], "rb").read()
with open(sys.argv[2], "w") as f:
    f.write("#ifndef BGREP_PTX_EMBED_H\n#define BGREP_PTX_EMBED_H\n#include <stddef.h>\n")
    f.write("static const unsigned char BGREP_PTX_DATA[] = {\n")
    for i in range(0, len(ptx), 16):
        f.write("  " + ", ".join(f"0x{b:02x}" for b in ptx[i:i+16]) + ",\n")
    f.write("  0x00\n};\n")
    f.write(f"static const size_t BGREP_PTX_SIZE = {len(ptx)}u;\n#endif\n")
PY
ar rcs "$WORKDIR/apps/bgrep/mallow/libbgrep_mallow.a" \
    "$WORKDIR/bgrep_avx512.o" "$WORKDIR/bgrep_avx2.o" "$WORKDIR/bgrep_base.o" \
    "$WORKDIR/ring_ops.o" "$WORKDIR/linux_iouring_syscalls.o"
(cd "$WORKDIR" && "$BLOOD" build apps/bgrep --release -o "$WORKDIR/bgrep-mallow")
echo "=== Shared-library audit (ldd bgrep-mallow) ==="
LDD_OUT="$(ldd "$WORKDIR/bgrep-mallow")"
echo "$LDD_OUT"
if echo "$LDD_OUT" | grep -vE 'linux-vdso|libc\.so\.6|ld-linux|^[[:space:]]*$' | grep -q .; then
    echo "ERROR: unexpected shared-library dependency in bgrep-mallow!" >&2
    exit 1
fi

echo ""
echo "=== 6. Generate Official Blood bench/README.md Corpus (log50m.txt + 10k tree/) ==="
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
gcc -O3 "$WORKDIR/gen_corpus.c" -o "$WORKDIR/gen_corpus"
"$WORKDIR/gen_corpus" "$WORKDIR/corpus"
GOT_SHA="$(sha256sum "$WORKDIR/corpus/log50m.txt" | awk '{print $1}')"
echo "log50m.txt sha256=$GOT_SHA"
if [ "$GOT_SHA" != "5cd8bb327d8124c941add4ff761722957628528ea7ac02b142b62b2ff62663a4" ]; then
    echo "ERROR: log50m.txt SHA-256 mismatch!" >&2
    exit 1
fi

echo ""
if [ -n "$KGREP_BIN" ]; then
    echo "=== 7. Part A — Parity & Four-Way CPU Race ($RUNS paired randomized runs) ==="
else
    echo "=== 7. Part A — Parity & Three-Way CPU Race ($RUNS paired randomized runs) ==="
fi
python3 - "$WORKDIR" "$RG" "$KGREP_BIN" "$RUNS" <<'PY'
import sys, os, time, random, statistics, subprocess, tempfile

WDIR, RG, KGREP, N = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
STOCK = os.path.join(WDIR, "bgrep-stock")
MALLOW = os.path.join(WDIR, "bgrep-mallow")
LOG = os.path.join(WDIR, "corpus", "log50m.txt")
TREE = os.path.join(WDIR, "corpus", "tree")
SRC = [os.path.join(WDIR, "std"), os.path.join(WDIR, "pkg"), os.path.join(WDIR, "apps")]
env = dict(os.environ, BGREP_NO_CACHE="1")
env.pop("MALLOW_BGREP", None)
env.pop("MALLOW_IOURING", None)
env.pop("MALLOW_CPU_TIER", None)

def run_full(cmd, e=env):
    p = subprocess.run(cmd, env=e, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    return p.returncode, p.stdout

# Edge-case parity across short/unterminated tails (0, 1, 63, 64, 65, 129 B) and all dispatch tiers
with tempfile.TemporaryDirectory() as td:
    edges = [
        ("empty_0.txt", b""),
        ("one_byte_1.txt", b"Z"),
        ("short_no_nl.txt", b"ERROR"),
        ("short_hit_tail.txt", b"foo\nbar ERROR"),
        ("dense_multi.txt", b"INFO INFO INFO\nERROR ERROR\n2026-12-10 2026-12-10"),
        ("unterm_63.txt", b"a"*55 + b"NEEDLE_A"),
        ("unterm_64.txt", b"a"*56 + b"NEEDLE_A"),
        ("unterm_65.txt", b"a"*57 + b"NEEDLE_A"),
        ("unterm_129.txt", b"a"*121 + b"NEEDLE_A"),
        ("single_char.txt", b"Z\nZ\nZZZ\nno\nZ"),
    ]
    for fn, data in edges:
        open(os.path.join(td, fn), "wb").write(data)
    for q in ["ERROR", "INFO", "NEEDLE_A", "2026-12-10", "QQQ_ABSENT_98765_MALLOW", "Z"]:
        for fn, _ in edges:
            fp = os.path.join(td, fn)
            args = ["--no-config", "-j1", "-c", q, fp]
            rs = run_full([STOCK] + args)
            rr = run_full([RG] + args)
            assert rs == rr, f"Stock vs rg edge parity failure: {fn} {q}"
            if KGREP:
                rk = run_full([KGREP] + args)
                assert rs == rk, f"Stock vs kgrep edge parity failure: {fn} {q}"
            for e_test in [env, dict(env, MALLOW_CPU_TIER="avx2"), dict(env, MALLOW_CPU_TIER="base"), dict(env, MALLOW_BGREP="0"), dict(env, MALLOW_IOURING="0")]:
                rm = run_full([MALLOW] + args, e_test)
                assert rs == rm, f"Edge parity failure: {fn} {q}"
edge_tools = "stock == mallow(avx512/avx2/base/MALLOW_BGREP=0/MALLOW_IOURING=0) == kgrep == rg" if KGREP else "stock == mallow(avx512/avx2/base/MALLOW_BGREP=0/MALLOW_IOURING=0) == rg"
print(f"EDGE-CASE & TIER PARITY: PASS (60 cases, 0 bytes different: {edge_tools})")

# Directory-walk edge-case parity (hidden, .gitignore, UTF-16 BOM, early/late NUL, symlinks, >64K lines)
with tempfile.TemporaryDirectory() as td:
    os.makedirs(os.path.join(td, "clean", "sub1"))
    os.makedirs(os.path.join(td, "clean", "sub2"))
    open(os.path.join(td, "clean", "sub1", "a.txt"), "wb").write(b"hello NEEDLE world\nno match\nNEEDLE\n")
    open(os.path.join(td, "clean", "sub1", ".hidden"), "wb").write(b"NEEDLE hidden\n")
    open(os.path.join(td, "clean", "sub2", "big.txt"), "wb").write(b"x" * 65533 + b"NEEDLE\n" + b"y" * 65530 + b"\nNEEDLE")
    open(os.path.join(td, "clean", "sub2", "longline.txt"), "wb").write(b"a" * 200000 + b"NEEDLE" + b"b" * 100000 + b"\n")
    open(os.path.join(td, "clean", "sub2", "early_nul.bin"), "wb").write(b"NEEDLE\n\x00NEEDLE\n")
    os.makedirs(os.path.join(td, "late", "d1"))
    open(os.path.join(td, "late", "d1", "late_nul.bin"), "wb").write(b"NEEDLE\n" + b"a" * 70000 + b"\x00NEEDLE\n")
    os.makedirs(os.path.join(td, "ig", "sub"))
    open(os.path.join(td, "ig", "sub", ".gitignore"), "wb").write(b"skip.txt\n")
    open(os.path.join(td, "ig", "sub", "skip.txt"), "wb").write(b"NEEDLE\n")
    open(os.path.join(td, "ig", "sub", "keep.txt"), "wb").write(b"NEEDLE\n")
    os.makedirs(os.path.join(td, "bom", "d"))
    open(os.path.join(td, "bom", "d", "u16.txt"), "wb").write(b"\xff\xfe" + "NEEDLE\n".encode("utf-16-le"))
    os.makedirs(os.path.join(td, "sym", "d"))
    open(os.path.join(td, "sym", "d", "real.txt"), "wb").write(b"NEEDLE\n")
    os.symlink(os.path.join(td, "sym", "d", "real.txt"), os.path.join(td, "sym", "d", "link.txt"))
    walk_edges = [
        ["--no-config", "-j1", "-c", "NEEDLE", os.path.join(td, "clean")],
        ["--no-config", "-c", "NEEDLE", os.path.join(td, "clean")],
        ["--no-config", "-j1", "-c", "--hidden", "NEEDLE", os.path.join(td, "clean")],
        ["--no-config", "-c", "--hidden", "NEEDLE", os.path.join(td, "clean")],
        ["--no-config", "-c", "-I", "NEEDLE", os.path.join(td, "clean")],
        ["--no-config", "-c", "--include-zero", "NEEDLE", os.path.join(td, "clean")],
        ["--no-config", "-j1", "-c", "NEEDLE", os.path.join(td, "late")],
        ["--no-config", "-c", "NEEDLE", os.path.join(td, "late")],
        ["--no-config", "-j1", "-c", "NEEDLE", os.path.join(td, "ig")],
        ["--no-config", "-c", "NEEDLE", os.path.join(td, "ig")],
        ["--no-config", "-c", "--no-ignore", "NEEDLE", os.path.join(td, "ig")],
        ["--no-config", "-j1", "-c", "NEEDLE", os.path.join(td, "bom")],
        ["--no-config", "-c", "NEEDLE", os.path.join(td, "bom")],
        ["--no-config", "-j1", "-c", "NEEDLE", os.path.join(td, "sym")],
        ["--no-config", "-c", "NEEDLE", os.path.join(td, "sym")],
        ["--no-config", "-c", "NEEDLE", os.path.join(td, "clean"), os.path.join(td, "ig"), os.path.join(td, "bom")],
    ]
    for eargs in walk_edges:
        rr = run_full([RG] + eargs)
        for ev in [env, dict(env, MALLOW_BGREP="0"), dict(env, MALLOW_IOURING="0")]:
            rm = run_full([MALLOW] + eargs, ev)
            assert rm[0] == rr[0] and sorted(rm[1].splitlines()) == sorted(rr[1].splitlines()), f"Walk edge parity failure: {eargs}"
print(f"WALK EDGE-CASE PARITY: PASS ({len(walk_edges)} directory edge cases x 3 modes, 0 bytes different vs rg)")

workloads = [
    ("log_count_1t (ERROR)",       ["--no-config", "-j1", "-c", "ERROR", LOG]),
    ("log_rare_1t (NEEDLE_A)",     ["--no-config", "-j1", "-c", "NEEDLE_A", LOG]),
    ("log_absent_1t (ABSENT)",     ["--no-config", "-j1", "-c", "QQQ_ABSENT_98765_MALLOW", LOG]),
    ("log_common_1t (INFO)",       ["--no-config", "-j1", "-c", "INFO", LOG]),
    ("log_dense_1t (2026-12-10)",  ["--no-config", "-j1", "-c", "2026-12-10", LOG]),
    ("tree_count_1t (10k)",        ["--no-config", "-j1", "-c", "NEEDLE_A", TREE]),
    ("tree_count_mt (10k)",        ["--no-config", "-c", "NEEDLE_A", TREE]),
    ("repo_count_1t (137MB INFO)", ["--no-config", "-j1", "-c", "INFO"] + SRC),
    ("repo_count_mt (137MB INFO)", ["--no-config", "-c", "INFO"] + SRC),
    ("log_regex_1t (ERR|WARN)",    ["--no-config", "-j1", "-c", "ERROR|WARN", LOG]),
]

for name, args in workloads:
    rs = run_full([STOCK] + args)
    rm = run_full([MALLOW] + args)
    r0 = run_full([MALLOW] + args, dict(env, MALLOW_BGREP="0"))
    ri0 = run_full([MALLOW] + args, dict(env, MALLOW_IOURING="0"))
    rr = run_full([RG] + args)
    rk = run_full([KGREP] + args) if KGREP else None
    if "tree_" in name or "repo_" in name:
        assert rs[0] == rm[0] == r0[0] == ri0[0] == rr[0]
        assert sorted(rs[1].splitlines()) == sorted(rm[1].splitlines()) == sorted(r0[1].splitlines()) == sorted(ri0[1].splitlines()) == sorted(rr[1].splitlines())
        if rk is not None:
            assert rs[0] == rk[0] and sorted(rs[1].splitlines()) == sorted(rk[1].splitlines()), f"kgrep parity failure on {name}"
    else:
        assert rs == rm == r0 == ri0 == rr, f"Parity failure on {name}"
        if rk is not None:
            assert rs == rk, f"kgrep parity failure on {name}"
if KGREP:
    print("WORKLOAD PARITY: PASS (10/10 workloads 0 bytes different: stock == mallow == MALLOW_BGREP=0 == MALLOW_IOURING=0 == kgrep == rg)\n")
else:
    print("WORKLOAD PARITY: PASS (10/10 workloads 0 bytes different: stock == mallow == MALLOW_BGREP=0 == MALLOW_IOURING=0 == rg)\n")

def run_wait4(cmd):
    t0 = time.perf_counter()
    p = subprocess.Popen(cmd, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    _, _, ru = os.wait4(p.pid, 0)
    return (time.perf_counter() - t0) * 1000.0, (ru.ru_utime + ru.ru_stime) * 1000.0

def boot_ci(a, b, B=5000, seed=42):
    rng = random.Random(seed)
    n = len(a)
    ratios = []
    for _ in range(B):
        idx = [rng.randrange(n) for _ in range(n)]
        ratios.append(statistics.median(a[i] for i in idx) / statistics.median(b[i] for i in idx))
    ratios.sort()
    return ratios[int(0.025 * B)], ratios[int(0.975 * B)]

rng = random.Random(202799)
if KGREP:
    print(f"{'Workload':<27} | {'Stock':>6} {'Mallow':>6} {'kgrep':>6} {'rg':>6} | {'vs Stock (95% CI)':^20} | {'vs kgrep (95% CI)':^20} | {'vs rg (95% CI)':^20} | {'CPU S/M':>7}")
    print("-" * 136)
else:
    print(f"{'Workload':<27} | {'Stock':>6} {'Mallow':>6} {'rg':>6} | {'vs Stock (95% CI)':^22} | {'vs rg (95% CI)':^22} | {'CPU S/M':>7}")
    print("-" * 109)

for name, args in workloads:
    cmds = [("s", [STOCK]+args), ("m", [MALLOW]+args), ("r", [RG]+args)]
    if KGREP:
        cmds.insert(2, ("k", [KGREP]+args))
    for _ in range(3):
        for _, c in cmds: run_wait4(c)
    W = {t: [] for t, _ in cmds}; C = {t: [] for t, _ in cmds}
    for _ in range(N):
        order = list(cmds); rng.shuffle(order)
        for tag, c in order:
            w, cp = run_wait4(c)
            W[tag].append(w); C[tag].append(cp)
    ws, wm, wr = statistics.median(W["s"]), statistics.median(W["m"]), statistics.median(W["r"])
    cs, cm = statistics.median(C["s"]), statistics.median(C["m"])
    ls, hs = boot_ci(W["s"], W["m"])
    lr, hr = boot_ci(W["r"], W["m"])
    if KGREP:
        wk = statistics.median(W["k"])
        lk, hk = boot_ci(W["k"], W["m"])
        print(f"{name:<27} | {ws:6.2f} {wm:6.2f} {wk:6.2f} {wr:6.2f} | {ws/wm:5.2f}x [{ls:4.2f}, {hs:4.2f}] | {wk/wm:5.2f}x [{lk:4.2f}, {hk:4.2f}] | {wr/wm:5.2f}x [{lr:4.2f}, {hr:4.2f}] | {cs/cm:6.2f}x")
    else:
        print(f"{name:<27} | {ws:6.2f} {wm:6.2f} {wr:6.2f} | {ws/wm:5.2f}x [{ls:4.2f}, {hs:4.2f}] | {wr/wm:5.2f}x [{lr:4.2f}, {hr:4.2f}] | {cs/cm:6.2f}x")
PY

echo ""
echo "=== 8. Syscall Audit on tree_count_1t (10,000 files) ==="
cat > "$WORKDIR/count_syscalls.c" <<'EOF'
#define _GNU_SOURCE
#include <sys/ptrace.h>
#include <sys/wait.h>
#include <sys/user.h>
#include <sys/syscall.h>
#include <unistd.h>
#include <stdio.h>
#include <stdint.h>

static uint64_t counts[512];

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    pid_t pid = fork();
    if (pid == 0) {
        if (ptrace(PTRACE_TRACEME, 0, 0, 0) < 0) _exit(126);
        raise(SIGSTOP);
        execvp(argv[1], argv + 1);
        _exit(127);
    }
    int status = 0;
    waitpid(pid, &status, 0);
    if (!WIFSTOPPED(status)) return 126;
    ptrace(PTRACE_SETOPTIONS, pid, 0, PTRACE_O_TRACESYSGOOD);
    int entering = 1;
    uint64_t total = 0;
    for (;;) {
        ptrace(PTRACE_SYSCALL, pid, 0, 0);
        if (waitpid(pid, &status, 0) < 0) break;
        if (WIFEXITED(status) || WIFSIGNALED(status)) break;
        if (WIFSTOPPED(status) && (WSTOPSIG(status) == (SIGTRAP | 0x80))) {
            if (entering) {
                struct user_regs_struct regs;
                ptrace(PTRACE_GETREGS, pid, 0, &regs);
                uint64_t nr = regs.orig_rax;
                if (nr < 512) counts[nr]++;
                total++;
            }
            entering = !entering;
        }
    }
    fprintf(stderr, "total=%lu openat=%lu read=%lu close=%lu getdents64=%lu fstatfs=%lu io_uring_enter=%lu\n",
            (unsigned long)total, (unsigned long)counts[SYS_openat], (unsigned long)counts[SYS_read],
            (unsigned long)counts[SYS_close], (unsigned long)counts[SYS_getdents64],
            (unsigned long)counts[SYS_fstatfs], (unsigned long)counts[426]);
    return WIFEXITED(status) ? WEXITSTATUS(status) : 1;
}
EOF
if gcc -O2 "$WORKDIR/count_syscalls.c" -o "$WORKDIR/count_syscalls" 2>/dev/null; then
    printf "  bgrep-stock      : "
    BGREP_NO_CACHE=1 "$WORKDIR/count_syscalls" "$WORKDIR/bgrep-stock" --no-config -j1 -c NEEDLE_A "$WORKDIR/corpus/tree" >/dev/null || true
    printf "  bgrep-mallow     : "
    BGREP_NO_CACHE=1 "$WORKDIR/count_syscalls" "$WORKDIR/bgrep-mallow" --no-config -j1 -c NEEDLE_A "$WORKDIR/corpus/tree" >/dev/null || true
    printf "  MALLOW_IOURING=0 : "
    BGREP_NO_CACHE=1 MALLOW_IOURING=0 "$WORKDIR/count_syscalls" "$WORKDIR/bgrep-mallow" --no-config -j1 -c NEEDLE_A "$WORKDIR/corpus/tree" >/dev/null || true
    if [ -n "$KGREP_BIN" ]; then
        printf "  kgrep            : "
        BGREP_NO_CACHE=1 "$WORKDIR/count_syscalls" "$KGREP_BIN" --no-config -j1 -c NEEDLE_A "$WORKDIR/corpus/tree" >/dev/null || true
    fi
fi

if [ "$SKIP_GPU" = "1" ]; then
    echo ""
    echo "=== 9. Part B skipped (SKIP_GPU=1) ==="
    exit 0
fi

echo ""
echo "=== 9. Part B — Resident-VRAM GPU Escalation (200 interleaved queries) ==="
python3 - "$WORKDIR/queries_200.txt" <<'PY'
import sys
absent = [f"QQQ_ABSENT_{98765+i}_MALLOW" for i in range(40)]
rare = (["NEEDLE_A", "NEEDLE_B"] +
        [f"req=000{1000+i:04d}" for i in range(18)] +
        [f"host=node-{100+i:03d}" for i in range(10)] +
        [f"ms={100+i} trace=0" for i in range(10)])
medium = (["ERROR", "DEBUG", "WARN", "level=ERROR", "level=DEBUG", "level=WARN",
           "msg=alpha", "msg=beta", "msg=gamma", "msg=delta", "msg=epsilon", "msg=zeta",
           "msg=eta", "msg=theta", "msg=iota", "msg=kappa", "msg=lambda", "msg=mu",
           "svc=svc-01", "svc=svc-02", "svc=svc-03", "svc=svc-04", "svc=svc-05",
           "svc=svc-06", "svc=svc-07", "svc=svc-08", "svc=svc-09", "svc=svc-10",
           "svc=svc-11", "svc=svc-12", "svc=svc-13", "svc=svc-14", "svc=svc-15",
           "svc=svc-16", "svc=svc-17", "svc=svc-18", "svc=svc-19", "svc=svc-20",
           "host=node-001", "host=node-002"])
common = (["INFO", "level=INFO", "level=INFO svc=", "INFO svc=svc-",
           "2026-12-10T12:", "2026-12-10T13:", "2026-12-10T14:", "2026-12-10T15:",
           "ms=1", "ms=2", "ms=3", "ms=4", "ms=5", "ms=6", "ms=7", "ms=8", "ms=9",
           "svc=svc-0", "svc=svc-1", "svc=svc-2", "svc=svc-3",
           "host=node-0", "host=node-1", "trace=0", "trace=1", "trace=2", "trace=3",
           "trace=a", "trace=b", "trace=c", "trace=d", "trace=e", "trace=f",
           "req=00", "req=01", "req=02", "req=03", "req=04", "INFO ", "Z level=INFO"])
dense = (["2026-12-10", "2026-12-10T", "Z level=", "svc=svc-", "host=node-",
          "req=0", "ms=", "trace=", "msg=", "Z ",
          "2026-", "-12-10", "12-10T", "level=", "svc=", "host=", "node-",
          "req=", " ms=", " trace=", " msg=", "2026-12", "0Z ", "Z",
          "2026-12-10T1", "level=", "svc=svc", "host=no", " trace", " msg=",
          "=", "-", "0", "2", "s", "e", "t", "l", "m", "n"])
queries = []
for i in range(40):
    queries.extend([absent[i], rare[i], medium[i], common[i], dense[i]])
with open(sys.argv[1], "w") as f:
    for q in queries:
        f.write(q + "\n")
PY

MALLOW_GPU=1 "$WORKDIR/bgrep-mallow" --gpu-resident --queries "$WORKDIR/queries_200.txt" "$WORKDIR/corpus/log50m.txt" > "$WORKDIR/gpu_out.tsv"
MALLOW_GPU=0 "$WORKDIR/bgrep-mallow" --gpu-resident --queries "$WORKDIR/queries_200.txt" "$WORKDIR/corpus/log50m.txt" > "$WORKDIR/cpu_out.tsv"
diff -u "$WORKDIR/gpu_out.tsv" "$WORKDIR/cpu_out.tsv"
echo "GPU vs CPU FALLBACK PARITY: 0 BYTES DIFFERENT across 200 queries!"
echo ""
"$WORKDIR/bgrep-mallow" --gpu-resident --bench --queries "$WORKDIR/queries_200.txt" "$WORKDIR/corpus/log50m.txt"
