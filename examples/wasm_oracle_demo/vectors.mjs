import { readFileSync } from "node:fs";

const bytes = readFileSync(process.argv[2]);
const { instance } = await WebAssembly.instantiate(bytes, {});
const { html_classify_ref, blend_ref } = instance.exports;
console.error(`Node ${process.version}, V8 ${process.versions.v8}, Wasm v1, ${bytes.length} bytes`);

for (let c = 0; c < 256; ++c) console.log(c, html_classify_ref(c));
function sample(s, d, a) {
  console.log(s, d, a, blend_ref(s, d, a).toString());
}
const edges = [0, 1, 2, 126, 127, 128, 129, 253, 254, 255];
for (const s of edges) for (const d of edges) for (const a of edges) sample(s, d, a);

let seed = 0xc9a;
function byte() {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed >>> 24;
}
for (let i = 0; i < 10000; ++i) sample(byte(), byte(), byte());
