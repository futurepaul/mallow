#!/usr/bin/env python3
"""Check certified Mallow builds against per-root, per-target emission budgets.

Run --update to refresh the in-tree baseline. With --corpus-dir, report on
// @root files (or all .mlw files if none are marked) and their declared
CPU/Wasm targets (all three if undeclared). Supply --baseline to compare or
update an external ledger. Emission limits include total and loop stack ops
and Wasm code section bytes. TV skips may never increase.
"""

import argparse
from collections import Counter
import json
import math
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


REPO = Path(__file__).resolve().parents[1]
TARGETS = ("x86_64", "arm64", "wasm32")

# Independent of the baseline so removing a measurement cannot disable a check.
# Include SIMD, calls, spills, nested loops, data sections and known TV skips.
CORPUS = {
    "examples/find_byte.mlw": ("x86_64",),
    "examples/hello_add_bytes.mlw": ("x86_64",),
    "examples/interop/kernel/add_bytes.mlw": ("x86_64",),
    "examples/lean_spec_demo/demo.mlw": ("x86_64",),
    "examples/paeth_select.mlw": ("x86_64",),
    "examples/vector_clipf.mlw": ("x86_64",),
    "pkg/audio/audio_base.mlw": TARGETS,
    "pkg/bytes/add_arm64.mlw": ("arm64",),
    "pkg/bytes/add_avx2.mlw": ("x86_64",),
    "pkg/jit/guest/call_private.mlw": TARGETS,
    "pkg/jit/guest/wasm_three_slices.mlw": TARGETS,
    "pkg/paint/kernels/paint_cpu.mlw": TARGETS,
    "pkg/search/search_arm64.mlw": ("arm64",),
    "pkg/search/search_base.mlw": ("x86_64",),
    "tests/byte_simd/arm64-bounds.mlw": ("arm64",),
    "tests/byte_simd/arm64-spill.mlw": ("arm64",),
    "tests/byte_simd/arm64.mlw": ("arm64",),
    "tests/byte_simd/cold.mlw": ("x86_64", "arm64"),
    "tests/byte_simd/x86_64-bounds.mlw": ("x86_64",),
    "tests/byte_simd/x86_64-spill.mlw": ("x86_64",),
    "tests/byte_simd/x86_64.mlw": ("x86_64",),
    "tests/corpus/arm64_inline_neon_alias.mlw": ("arm64",),
    "tests/corpus/arm64_jump_widen.mlw": ("arm64",),
    "tests/corpus/arm64_mul_const_bound.mlw": ("arm64",),
    "tests/corpus/arm64_rodata_slice_len.mlw": ("arm64",),
    "tests/corpus/cold_shared_epilogue.mlw": ("x86_64", "arm64"),
    "tests/corpus/dom_codec.mlw": TARGETS,
    "tests/corpus/examples/assemblium/dom_codec.mlw": ("x86_64",),
    "tests/corpus/examples/goose_pool_tree.mlw": TARGETS,
    "tests/corpus/examples/wasm_demo.mlw": ("wasm32",),
    "tests/corpus/inline_short_circuit.mlw": ("x86_64", "arm64"),
    "tests/corpus/mixed_width.mlw": TARGETS,
    "tests/corpus/pool_and_layout_arr.mlw": TARGETS,
    "tests/corpus/raw_byte_rodata.mlw": TARGETS,
    "tests/corpus/scalar_select.mlw": ("x86_64", "wasm32"),
    "tests/corpus/split_views.mlw": TARGETS,
    "tests/corpus/switchblade_search.mlw": TARGETS,
    "tests/corpus/web_kv_server/kv_store.mlw": ("x86_64",),
    "tests/corpus/x86_fp_conv_store.mlw": ("x86_64",),
    "tests/scalar_float/scalar.mlw": ("x86_64",),
}


def discover(directory):
    marked, files = {}, {}
    for path in sorted(directory.rglob("*.mlw")):
        source = path.read_text(encoding="utf-8")
        roots = marked if re.search(r"(?m)^\s*//\s*@root\b", source) else files
        decl = re.search(r"(?m)^\s*target\s+([^;]+);", re.sub(r"//.*", "", source))
        names = re.findall(r"\w+", decl[1]) if decl else TARGETS
        roots[path.relative_to(directory).as_posix()] = [t for t in TARGETS if t in names]
    corpus = {p: ts for p, ts in (marked or files).items() if ts}
    if not corpus:
        raise ValueError(f"no CPU or Wasm roots found in {directory}")
    return corpus


def tv_metrics(output):
    # Count the full per-procedure reasons. The summary folds rare ones into "other".
    summary = re.search(r"(?m)^tv: compared (\d+)/(\d+) procs", output)
    compared = len(re.findall(r"(?m)^  tv compared: proc ", output))
    reasons = re.findall(r"(?m)^  tv skipped: proc .*?, line \d+: (.+)$", output)
    total = compared + len(reasons)
    if not total or not summary or (compared, total) != tuple(map(int, summary.groups())):
        raise ValueError("missing, empty or inconsistent --tv-report")
    return dict(tv_compared=compared, tv_skipped=len(reasons), tv_skip_reasons=Counter(reasons))


def gas_metrics(assembly, target):
    """Count Mallow GAS instructions in .text. Loops are spans of backward branches."""
    x86 = target == "x86_64"
    stack_mem = re.compile(r"\[[^]]*\b(?:rsp|rbp)\b" if x86 else r"\[\s*(?:sp|x29)\b")
    branch = re.compile(r"j\w+|loop\w*" if x86 else r"b(?:\.\w+)?|[ct]bn?z")
    labels, ends, stack = {}, {}, []
    in_text = labelled = False
    moves = trampolines = 0
    for raw in assembly.splitlines():
        line = raw.partition("#" if x86 else "//")[0].strip()
        if not line:
            continue
        if line.startswith((".text", ".section", ".data", ".bss")):
            in_text = line.startswith((".text", ".section .text"))
            continue
        if not in_text:
            continue
        pc = len(stack)
        if line.endswith(":"):
            labels[line[:-1]] = pc
            labelled = True
            continue
        if line.startswith("."):
            continue
        op, *args = line.split(None, 1)
        operands = args[0] if args else ""
        if op == "mov" and re.fullmatch(r"(\w+),\s*\1", operands):
            moves += 1
        if labelled and op in ("jmp", "b"):
            trampolines += 1
        labelled = False
        # Include implicit pushes/pops. LEA only computes an address.
        memory = op != "lea" and bool(stack_mem.search(operands))
        stack.append(op in ("push", "pop") or memory)
        if branch.fullmatch(op):
            dest = operands.rsplit(",", 1)[-1].strip()
            if dest in labels:
                ends[labels[dest]] = pc

    if not stack:
        raise ValueError("no GAS instructions found in .text")
    # Union overlapping and nested loop spans so each stack access counts once.
    last = -1
    loop_stack = 0
    for pc, access in enumerate(stack):
        last = max(last, ends.get(pc, -1))
        if access and pc <= last:
            loop_stack += 1
    return dict(insns=len(stack), self_moves=moves, stack_ops=sum(stack),
                loop_stack_ops=loop_stack, trampolines=trampolines)


def wasm_code_bytes(data):
    """Read the code section payload size, excluding data and custom sections."""
    if not data.startswith(b"\0asm\x01\0\0\0"):
        raise ValueError("invalid Wasm header")
    pos = 8
    while pos < len(data):
        section = data[pos]
        pos += 1
        size = 0
        # Wasm section sizes are unsigned LEB128 u32 values.
        for shift in range(0, 35, 7):
            if pos >= len(data):
                raise ValueError("missing Wasm section size")
            byte = data[pos]
            pos += 1
            size |= (byte & 127) << shift
            if byte < 128:
                break
        else:
            raise ValueError("invalid Wasm section size")
        if pos + size > len(data):
            raise ValueError("truncated Wasm section")
        if section == 10 and size:
            return size
        pos += size
    raise ValueError("missing Wasm code section")


def measure(mallow, directory, root, target, tmp):
    fmt = "wasm" if target == "wasm32" else "gas"
    artifact = tmp / ("out." + fmt)
    artifact.unlink(missing_ok=True)
    cmd = [mallow, "build", "--deny-unsafe", "--tv-report", "--target", target,
           "--emit", fmt, "-o", artifact, "./" + root]
    run = subprocess.run(cmd, cwd=directory, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, encoding="utf-8")
    if run.returncode:
        raise ValueError(f"certified build failed ({run.returncode})\n{run.stdout.strip()}")
    metrics = tv_metrics(run.stdout)
    if fmt == "wasm":
        metrics["wasm_code_bytes"] = wasm_code_bytes(artifact.read_bytes())
    else:
        metrics.update(gas_metrics(artifact.read_text(encoding="utf-8"), target))
    return {"certified": True, **metrics}


def load_baseline(path):
    report = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(report, dict) or not isinstance(report.get("roots"), dict):
        raise ValueError(f"{path}: expected a ledger with a roots object")
    for root, targets in report["roots"].items():
        if not isinstance(targets, dict) or not all(isinstance(t, dict) for t in targets.values()):
            raise ValueError(f"{path}: invalid targets for {root}")
    return report["roots"]


def compare(previous, current, tolerance):
    errors = []
    for root in sorted(previous.keys() | current.keys()):
        before, after = previous.get(root, {}), current.get(root, {})
        for target in sorted(before.keys() | after.keys()):
            name = f"{root} [{target}]"
            if target not in after:
                errors.append(f"{name} missing from corpus")
                continue
            if target not in before:
                errors.append(f"{name} missing from baseline")
                continue
            old, new = before[target], after[target]
            if not new["certified"]:
                continue  # The build error is already reported.
            for key in new:
                if key in ("certified", "tv_compared", "tv_skip_reasons"):
                    continue
                limit = 0 if key == "tv_skipped" else tolerance
                if key not in old or type(old[key]) is not int or old[key] < 0:
                    errors.append(f"{name} invalid baseline {key}")
                elif (new[key] - old[key]) * 100 > old[key] * limit:
                    errors.append(f"{name} {key} increased {old[key]} -> {new[key]} "
                                  f"(allowed {limit:g}%)")
    return errors


def print_summary(status, results):
    pairs = sum(map(len, results.values()))
    print(f"{status}  {len(results)} roots, {pairs} root/target pairs")
    for target in TARGETS:
        rows = [r[target] for r in results.values() if target in r and r[target]["certified"]]
        if not rows:
            continue
        totals = Counter()
        for row in rows:
            totals.update({k: v for k, v in row.items() if type(v) is int})
        print(f"  {target}: {len(rows)} certified, " +
              ", ".join(f"{k}={v}" for k, v in totals.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mallow", help="compiler (default: target/mallow or mallow on PATH)")
    parser.add_argument("--baseline", type=Path, help="default: tests/corpus_ledger.json")
    parser.add_argument("--corpus-dir", type=Path, help="scan external roots, report only by default")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--update", action="store_true", help="replace baseline after all builds succeed")
    mode.add_argument("--check", action="store_true", help="compare with baseline (default in-tree)")
    parser.add_argument("--tolerance-pct", type=float, default=0.0,
                        help="allowed growth per emission metric, never applied to TV skips")
    parser.add_argument("--json", action="store_true", help="print the full report as JSON")
    args = parser.parse_args()
    if not math.isfinite(args.tolerance_pct) or args.tolerance_pct < 0:
        parser.error("--tolerance-pct must be finite and non-negative")
    if args.corpus_dir and (args.update or args.check) and not args.baseline:
        parser.error("provide --baseline for an external --update or --check")

    local = REPO / "target/mallow"
    mallow = shutil.which(args.mallow or (str(local) if local.is_file() else "mallow"))
    if not mallow:
        parser.error("compiler not found or not executable, pass --mallow PATH")
    mallow = Path(mallow).absolute()
    directory = args.corpus_dir or REPO
    baseline = args.baseline or REPO / "tests/corpus_ledger.json"
    check = not args.update and (not args.corpus_dir or args.baseline is not None)
    previous = load_baseline(baseline) if check else None
    corpus = discover(directory) if args.corpus_dir else CORPUS
    results, errors = {}, []
    with tempfile.TemporaryDirectory() as tmp:
        for root, targets in corpus.items():
            results[root] = {}
            for target in targets:
                try:
                    metrics = measure(mallow, directory, root, target, Path(tmp))
                except (ValueError, OSError) as exc:
                    errors.append(f"{root} [{target}] {exc}")
                    metrics = {"certified": False}
                results[root][target] = metrics

    report = {"roots": results}
    if check:
        errors.extend(compare(previous, results, args.tolerance_pct))
    if args.update and not errors:
        baseline.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    if errors:
        report["errors"] = errors
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        for error in errors:
            print(f"error: {error}", file=sys.stderr)
        status = "updated" if args.update else "PASS" if check else "report"
        print_summary("FAIL" if errors else status, results)
    return int(bool(errors))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as error:
        sys.exit(f"corpus ledger: {error}")
