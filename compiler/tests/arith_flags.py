"""Differential oracle for Mallow arithmetic flags.

Run with 'build /path/to/mallow' in a scratch directory on Linux. Run
'native flags.so' or 'native flags.dylib' after linking the corresponding
object on its host. 'node flags.js' checks the same cases on Wasm.
On x86-64 Linux, 'bench /path/to/mallow' compares checked i32 loops.
Run the latter under taskset to pin it to a single CPU.
"""
import ctypes
import itertools
import json
import os
import random
import statistics
import subprocess
import sys
import time
from pathlib import Path


def operations():
    for bits in (32, 64):
        for signed in (True, False):
            for op in ("add_ovf", "sub_ovf", "mul_ovf", "add_carry", "sub_borrow"):
                chain = op in ("add_carry", "sub_borrow")
                if not (chain and signed):
                    yield op, bits, signed, chain


def kernels():
    yield "target x86_64, arm64, wasm32;"
    for op, bits, signed, chain in operations():
        ty = ("i" if signed else "u") + str(bits)
        arg, cin = (", c: bool", ", c") if chain else ("", "")
        for out, ret in (("r", ty), ("f", "bool")):
            yield f"""export proc {op}_{ty}_{out}(a: {ty}, b: {ty}{arg}) -> {ret} {{
  lease (r, f) = {op}(a, b{cin});
  return {out};
}}"""
    args = ", ".join(f"{side}{i}: u64" for side in "ab" for i in range(4))
    for op in ("add_carry", "sub_borrow"):
        for out in ("r0", "r1", "r2", "r3", "c3"):
            ty = "bool" if out == "c3" else "u64"
            yield f"export proc {op}_256_{out}({args}) -> {ty} {{"
            c = "false"
            for i in range(4):
                yield f"  lease (r{i}, c{i}) = {op}(a{i}, b{i}, {c});"
                c = f"c{i}"
            yield f"  return {out};\n}}"


def operands(bits, signed, rng):
    high = 1 << (bits - 1)
    mask = high * 2 - 1
    values = {0, 1, 2, high - 2, high - 1, high, high + 1, mask - 1, mask}
    for k in range(16, bits, 16):
        values.update(((1 << k) - 1, 1 << k, (1 << k) + 1))
    values = sorted(x - high * 2 if signed and x >= high else x for x in values)
    yield from itertools.product(values, repeat=2)
    for _ in range(1000):
        offset = high if signed else 0
        yield rng.getrandbits(bits) - offset, rng.getrandbits(bits) - offset


def cases():
    rng = random.Random(0xADC)
    for op, bits, signed, chain in operations():
        ty = ("i" if signed else "u") + str(bits)
        lo = -(1 << (bits - 1)) if signed else 0
        hi = lo + (1 << bits)
        for a, b in operands(bits, signed, rng):
            for c in range(2 if chain else 1):
                if op.startswith("add"):
                    z = a + b + c
                elif op.startswith("sub"):
                    z = a - b - c
                else:
                    z = a * b
                args = [a, b, c] if chain else [a, b]
                yield f"{op}_{ty}_r", bits, args, bits, z % (1 << bits)
                yield f"{op}_{ty}_f", bits, args, 1, int(not lo <= z < hi)
    for a, b in operands(256, False, rng):
        args = [(x >> (64 * i)) % (1 << 64) for x in (a, b) for i in range(4)]
        for op, z in (("add_carry", a + b), ("sub_borrow", a - b)):
            for i in range(4):
                yield f"{op}_256_r{i}", 64, args, 64, (z >> (64 * i)) % (1 << 64)
            yield f"{op}_256_c3", 64, args, 1, int(not 0 <= z < (1 << 256))


def build(mallow):
    Path("flags.mlw").write_text("\n\n".join(kernels()) + "\n")
    for target, fmt, out in (("x86_64", "elf", "flags.o"), ("arm64", "elf", "arm.o"),
                             ("arm64", "macho", "mac.o"), ("wasm32", "wasm", "flags.wasm")):
        subprocess.run([mallow, "build", "--deny-unsafe", "--require-tv-all", "--target",
                        target, "--emit", fmt, "flags.mlw", "-o", out], check=True)
    with open("cases.json", "w") as f:
        json.dump([(fn, w, list(map(str, args)), n, str(z)) for fn, w, args, n, z in cases()], f)
    Path("flags.js").write_text("""
const fs = require('node:fs');
const mod = new WebAssembly.Module(fs.readFileSync('flags.wasm'));
const {exports: ops} = new WebAssembly.Instance(mod);
let count = 0;
for (const [fn, width, args, bits, expected] of JSON.parse(fs.readFileSync('cases.json'))) {
  const xs = args.map((x, i) => width === 64 && !(i === 2 && args.length === 3) ? BigInt(x) : Number(x));
  const actual = BigInt.asUintN(bits === 1 ? 32 : bits, BigInt(ops[fn](...xs)));
  if (actual !== BigInt(expected)) throw Error(fn + ' ' + args + ' got ' + actual + ' expected ' + expected);
  count++;
}
console.log(count, 'Wasm results, 0 mismatches');
""")


def native(path):
    lib = ctypes.CDLL(str(Path(path).resolve()))
    count = 0
    types = {1: ctypes.c_uint8, 32: ctypes.c_uint32, 64: ctypes.c_uint64}
    for fn, w, args, n, expected in cases():
        f = getattr(lib, fn)
        if not f.argtypes:
            f.argtypes = [types[w]] * len(args)
            if len(args) == 3:
                f.argtypes = [types[w], types[w], types[1]]
            f.restype = types[n]
        actual = f(*args)
        if actual != expected:
            raise AssertionError((fn, args, actual, expected))
        count += 1
    print(count, "native results, 0 mismatches")


def bench(mallow):
    # Both paths unpack once, mask to stay on the integer fast path, and
    # re-box on exit. A separate overflowing call checks the bailout path.
    source = ["target x86_64;"]
    for op, symbol in (("add", "+"), ("mul", "*")):
        for variant, body in (
            ("flags", f"lease (r,f) = {op}_ovf(x,step); if f"),
            ("wide", f"lease w:i64 = i64(x) {symbol} i64(step); lease r:i32 = i32(w); if i64(r) != w"),
        ):
            source.append(f"""export proc {op}_{variant}(boxed:u64, step:i32, n:u64) -> u64 {{
    lease x:i32 = i32(boxed);
    lease i:u64 = 0;
    while i < n {{
        {body} {{ return 0x7ff8000000000000; }}
        x = r & 0x00ffffff;
        i += 1;
    }}
    return 0x7ff9000000000000 | u64(u32(x));
}}""")
    Path("bench.mlw").write_text("\n".join(source) + "\n")
    subprocess.run([mallow, "build", "--deny-unsafe", "--require-tv-all", "--target",
                    "x86_64", "--emit", "elf", "bench.mlw", "-o", "bench.o"], check=True)
    subprocess.run([os.getenv("BLOOD_CC", "cc"), "-shared", "bench.o", "-o", "bench.so"], check=True)
    lib = ctypes.CDLL(str(Path("bench.so").resolve()))
    n = 20_000_000
    for op, step in (("add", 47), ("mul", 17)):
        funcs = [getattr(lib, f"{op}_{variant}") for variant in ("flags", "wide")]
        for f in funcs:
            f.argtypes = [ctypes.c_uint64, ctypes.c_int32, ctypes.c_uint64]
            f.restype = ctypes.c_uint64
            assert f(0x7ff900007fffffff, step, n) == 0x7ff8000000000000
        times = [[], []]
        for sample in range(-3, 21):
            values = []
            for i in (sample & 1, 1 - (sample & 1)):
                start = time.perf_counter_ns()
                result = funcs[i](0x7ff9000000000003, step, n)
                elapsed = time.perf_counter_ns() - start
                if sample >= 0:
                    times[i].append(elapsed / n)
                values.append(result)
            assert values[0] == values[1] and values[0] != 0x7ff8000000000000
        flags, wide = map(statistics.median, times)
        print(f"{op} flags {flags:.4f} wide {wide:.4f} ns/op, {wide / flags:.3f}x")


if __name__ == "__main__":
    {"build": build, "native": native, "bench": bench}[sys.argv[1]](sys.argv[2])
