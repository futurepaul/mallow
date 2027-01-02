"""Execute the exact bytes embedded by export-lean. Requires Linux x86, CUDA and Node."""
import ctypes as ct
import math
import random
import struct
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def artifact(arch):
    source = (HERE / f"{arch}Step.lean").read_text()
    key = "elf" if arch == "X86" else "bytes"
    data = source.split(f'  {key} := hex "', 1)[1].split('"', 1)[0]
    return bytes.fromhex(data.replace("\\", ""))


def states(count):
    rng = random.Random(754)
    # Include negative zero, gradual underflow, cancellation and a case
    # where a fused multiply-add would retain a different low bit.
    rows = [(0, 0, 1, 0x3f800000), (0x80000000,) * 4,
            (0, 0xbfc00002, 0x3f800001, 0x3fc00000)]
    while len(rows) < count:
        if len(rows) % 2:
            row = struct.unpack("<4I", struct.pack("<4f", rng.uniform(-1e4, 1e4),
                                rng.uniform(-1e3, 1e3), rng.uniform(-50, 50), 1/60))
        else:
            row = tuple(rng.getrandbits(32) for _ in range(4))
            if any((v & 0x7f800000) == 0x7f800000 for v in row):
                continue
        rows.append(row)
    return rows


def gpu(rows):
    driver = ct.CDLL("libcuda.so.1")

    def call(name, *args):
        rc = getattr(driver, "cu" + name)(*args)
        if rc:
            raise RuntimeError(f"cu{name} failed with CUDA status {rc}")

    call("Init", 0)
    ctx, mod, fun, dst = (ct.c_void_p() for _ in range(4))
    call("DevicePrimaryCtxRetain", ct.byref(ctx), 0)
    call("CtxSetCurrent", ctx)
    call("ModuleLoadData", ct.byref(mod), artifact("Ptx"))
    call("ModuleGetFunction", ct.byref(fun), mod, b"step")
    call("MemAlloc_v2", ct.byref(dst), ct.c_size_t(4 * len(rows)))
    try:
        for i, row in enumerate(rows):
            inputs = [ct.c_uint64(dst.value + 4*i), ct.c_uint64(1), *map(ct.c_uint32, row)]
            params = (ct.c_void_p * 6)(*(ct.addressof(x) for x in inputs))
            call("LaunchKernel", fun, 1, 1, 1, 1, 1, 1, 0, None, params, None)
        result = (ct.c_uint32 * len(rows))()
        call("MemcpyDtoH_v2", result, dst, ct.sizeof(result))
        return result
    finally:
        call("MemFree_v2", dst)
        call("ModuleUnload", mod)
        call("DevicePrimaryCtxRelease_v2", 0)


def main():
    rows = states(16384)
    inputs = b"".join(struct.pack("<4I", *row) for row in rows)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        obj, lib, wasm = root / "step.o", root / "step.so", root / "step.wasm"
        obj.write_bytes(artifact("X86"))
        wasm.write_bytes(artifact("Wasm"))
        subprocess.run(["cc", "-shared", obj, "-o", lib], check=True)
        step = ct.CDLL(str(lib)).step
        step.argtypes = [ct.c_float] * 4
        step.restype = ct.c_float
        node = subprocess.run(["node", "-e", """
            const fs = require("node:fs");
            const mod = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
            const {step} = new WebAssembly.Instance(mod).exports;
            const b = fs.readFileSync(0);
            const out = Buffer.alloc(b.length / 4);
            for (let i = 0; i < b.length; i += 16) {
              out.writeFloatLE(step(b.readFloatLE(i), b.readFloatLE(i+4),
                                    b.readFloatLE(i+8), b.readFloatLE(i+12)), i/4);
            }
            process.stdout.write(out);
        """, str(wasm)], input=inputs, stdout=subprocess.PIPE, check=True).stdout
        cuda = gpu(rows)
        for i, args in enumerate(struct.iter_unpack("<4f", inputs)):
            value = step(*args)
            native, = struct.unpack("<I", struct.pack("<f", value))
            js, = struct.unpack_from("<I", node, i*4)
            if math.isnan(value) or native != js or native != cuda[i]:
                raise SystemExit(f"row {i} {rows[i]}: x86 {native:08x}, Wasm {js:08x}, PTX {cuda[i]:08x}")
        print(f"{len(rows)} states, x86-64 / Node Wasm / CUDA PTX, 0 differing bits")


if __name__ == "__main__":
    main()
