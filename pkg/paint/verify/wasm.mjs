// Runs the Wasm32 kernels in V8. The same file format, canaries and output line
// as host.h:  node wasm.mjs SCENE.bin OUT.rgba ROUNDS ARTIFACT_DIR
import { closeSync, openSync, readFileSync, writeSync } from "node:fs";
import assert from "node:assert/strict";

const [scenePath, outPath, roundsArg, artifacts] = process.argv.slice(2);
const file = readFileSync(scenePath);
const [magic, version, width, height, cmdCount, imageLen, maskLen, trail] =
  new Uint32Array(file.buffer.slice(file.byteOffset, file.byteOffset + 32));
assert.equal(magic, 0x4e43534d);
assert.equal(version, 1);

const module = new WebAssembly.Module(readFileSync(`${artifacts}/paint_cpu.wasm`));
assert.deepEqual(WebAssembly.Module.imports(module), []);
const kernels = new WebAssembly.Instance(module).exports;

// Memory: the scene file at BASE, then canaries, pixels, canaries.
const BASE = 4096, CANARIES = 256, CANARY = 0xa5c3965a;
const pixels = width * height;
const cmds = BASE + 32, images = cmds + cmdCount * 64, masks = images + imageLen * 4;
const start = masks + Math.ceil(maskLen / 4) * 4;
assert.equal(start + pixels * 4, BASE + file.length);
const fb = BASE + file.length, dst = fb + CANARIES * 4, end = dst + (pixels + CANARIES) * 4;
const missing = end - kernels.memory.buffer.byteLength;
if (missing > 0) kernels.memory.grow(Math.ceil(missing / 65536));
const bytes = new Uint8Array(kernels.memory.buffer), words = new Uint32Array(kernels.memory.buffer);
bytes.set(file, BASE);

function reset() {
  words.fill(CANARY, fb / 4, end / 4);
  bytes.copyWithin(dst, start, start + pixels * 4);
}

function draw(first, count) {
  for (let cmd = cmds + first * 64; count--; cmd += 64) {
    switch (words[cmd / 4]) {
      case 1: kernels.paint_fill_rect_rgba8(dst, pixels, cmd); break;
      case 2: kernels.paint_blend_over_rgba8(dst, pixels, images, imageLen, cmd); break;
      case 3: kernels.paint_linear_grad_rgba8(dst, pixels, cmd); break;
      case 4: kernels.paint_rounded_rect_rgba8(dst, pixels, cmd); break;
      case 5: kernels.paint_glyph_blit_rgba8(dst, pixels, masks, maskLen, cmd); break;
      default: assert.fail("unknown op");
    }
  }
}

function save(out) {
  for (let i = 0; i < CANARIES; ++i) {
    assert.equal(words[fb / 4 + i], CANARY);
    assert.equal(words[dst / 4 + pixels + i], CANARY);
  }
  assert.equal(writeSync(out, bytes, dst, pixels * 4), pixels * 4);
}

const out = openSync(outPath, "w"), times = [], rounds = trail ? 1 : Number(roundsArg);
for (let r = 0; r < rounds; ++r) {
  reset();
  const begin = process.hrtime.bigint();
  if (trail) {
    for (let i = 0; i < cmdCount; ++i) { draw(i, 1); save(out); }
  } else {
    draw(0, cmdCount);
  }
  times.push(process.hrtime.bigint() - begin);
}
if (!trail) save(out);
closeSync(out);
times.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
console.log(`${times[rounds >> 1]} Node ${process.version}, V8 ${process.versions.v8}`);
