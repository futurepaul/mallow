// Runs Mallow-compiled physics_cpu.wasm + raytracer_cpu.wasm in Node/V8.
// Usage: node wasm.mjs <artifact_dir> <num_frames> <ulp_nudge:0|1> <hashes.txt> [frames.rgba]
import { createHash } from "node:crypto";
import { closeSync, openSync, readFileSync, writeFileSync, writeSync } from "node:fs";
import assert from "node:assert/strict";

const [artDir, numFramesArg, ulpArg, hashPath, rawPath] = process.argv.slice(2);
const numFrames = Number(numFramesArg);
const ulpNudge = Number(ulpArg);

const W = 640, H = 360, PIXELS = W * H;
const NUM_SPHERES = 5, SPHERE_FLOATS = 12, HIT_FLOATS = 12, U2F_LEN = 640, SUBSTEPS = 4;

const physMod = new WebAssembly.Module(readFileSync(`${artDir}/physics_cpu.wasm`));
const rtMod = new WebAssembly.Module(readFileSync(`${artDir}/raytracer_cpu.wasm`));
assert.deepEqual(WebAssembly.Module.imports(physMod), []);
assert.deepEqual(WebAssembly.Module.imports(rtMod), []);
const phys = new WebAssembly.Instance(physMod).exports;
const rt = new WebAssembly.Instance(rtMod).exports;

const SPHERE_BITS = new Uint32Array([
  0xbfc2c0cc, 0x400dfef5, 0xbeebf7a5, 0x3f147ae1, 0x404217c9, 0x3f918c47, 0x3f7edf52, 0x3f47ae14, 0x436c0000, 0x43720000, 0x437c0000, 0x40000000,
  0x3fafe80a, 0x3ff7cb31, 0x3e9b1604, 0x3f000000, 0xc02390c6, 0xbed102ef, 0xbf4317db, 0x3ee66666, 0x43740000, 0x42400000, 0x42880000, 0x3fb33333,
  0xbb8df39d, 0x40388e74, 0x3f5832e3, 0x3ef5c28f, 0x3e846832, 0x3fa4acaf, 0xbfc3ec12, 0x3f147ae1, 0x437c0000, 0x43440000, 0x42300000, 0x3fa00000,
  0x3f3a2b88, 0x3fca1271, 0xbf8d145a, 0x3eeb851f, 0xbfeddb2b, 0xbe243fdf, 0x401bc1ee, 0x3ef5c28f, 0x42380000, 0x43040000, 0x437a0000, 0x3f933333,
  0xbf8dc6e5, 0x3fe45a96, 0x3f42c0e3, 0x3ee147ae, 0x3f898cea, 0xbe12e730, 0xbf9e95e8, 0x3eeb851f, 0x42180000, 0x435c0000, 0x430e0000, 0x3f800000,
]);
if (ulpNudge) SPHERE_BITS[0] = (SPHERE_BITS[0] + ulpNudge) >>> 0;

// Layout in physics_cpu.wasm memory
const P_SPH = 4096;
if (phys.memory.buffer.byteLength < P_SPH + 4096) phys.memory.grow(1);
new Uint32Array(phys.memory.buffer, P_SPH, NUM_SPHERES * SPHERE_FLOATS).set(SPHERE_BITS);

// Layout in raytracer_cpu.wasm memory
const R_SPH = 4096;
const R_U2F = R_SPH + 1024;
const R_FB = R_U2F + U2F_LEN * 4;
const R_HITS = R_FB + PIXELS * 4;
const R_END = R_HITS + PIXELS * HIT_FLOATS * 4;
const need = R_END - rt.memory.buffer.byteLength;
if (need > 0) rt.memory.grow(Math.ceil(need / 65536));

const u2fView = new Float32Array(rt.memory.buffer, R_U2F, U2F_LEN);
for (let i = 0; i < U2F_LEN; ++i) u2fView[i] = i;

const physSphBytes = new Uint8Array(phys.memory.buffer, P_SPH, NUM_SPHERES * SPHERE_FLOATS * 4);
const rtSphBytes = new Uint8Array(rt.memory.buffer, R_SPH, NUM_SPHERES * SPHERE_FLOATS * 4);
const fbBytes = new Uint8Array(rt.memory.buffer, R_FB, PIXELS * 4);

const nz = -0.0;
const lines = [];
const allHash = createHash("sha256");
const rawFd = rawPath ? openSync(rawPath, "w") : -1;

for (let fr = 0; fr < numFrames; ++fr) {
  if (fr > 0) {
    for (let s = 0; s < SUBSTEPS; ++s) {
      phys.physics_step(P_SPH, NUM_SPHERES * SPHERE_FLOATS, nz);
    }
  }
  rtSphBytes.set(physSphBytes);
  rt.rt_primary(R_HITS, PIXELS * HIT_FLOATS, R_SPH, NUM_SPHERES * SPHERE_FLOATS,
                R_U2F, U2F_LEN, W, H, W, H, nz);
  rt.rt_reflect(R_HITS, PIXELS * HIT_FLOATS, R_SPH, NUM_SPHERES * SPHERE_FLOATS, PIXELS, nz);
  rt.rt_pack(R_FB, PIXELS, R_HITS, PIXELS * HIT_FLOATS, PIXELS);

  const fhex = createHash("sha256").update(fbBytes).digest("hex");
  const phex = createHash("sha256").update(physSphBytes).digest("hex");
  allHash.update(fbBytes);
  lines.push(`${String(fr).padStart(3, "0")} ${fhex} ${phex}`);
  if (rawFd >= 0) writeSync(rawFd, fbBytes);
}

lines.push(`ALL ${allHash.digest("hex")}`);
writeFileSync(hashPath, lines.join("\n") + "\n");
if (rawFd >= 0) closeSync(rawFd);
