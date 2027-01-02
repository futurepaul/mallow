// Each exported function takes and returns integers. No NaN ever crosses
// the JS boundary as a Number. Build tiny modules directly from Wasm opcodes.
const fs = require('node:fs');
const section = (id, bytes) => [id, bytes.length, ...bytes];
function make(w, arg, result, op, binary = false) {
  const i = w === 32 ? 0x7f : 0x7e;
  const get = [0x20, 0, ...(arg ? [] : [w === 32 ? 0xbe : 0xbf])];
  const body = [0, ...get, ...(binary ? [0x20, 1, get[2]] : []), ...op,
                ...(result ? [] : [w === 32 ? 0xbc : 0xbd]), 0x0b];
  const mod = new WebAssembly.Module(Uint8Array.from([
    0,97,115,109,1,0,0,0,
    ...section(1, [1,0x60,2,arg || i,i,1,result || i]),
    ...section(3, [1,0]),
    ...section(7, [1,1,102,0,0]),
    ...section(10, [1,body.length,...body])
  ]));
  const f = new WebAssembly.Instance(mod).exports.f;
  const word = (x,t) => t === 0x7f ? Number(BigInt.asUintN(32,x)) : x;
  return (x,y) => BigInt.asUintN((result || i) === 0x7f ? 32 : 64,
      BigInt(f(word(x,arg || i),word(y,i)))).toString(16);
}
function ops(w) {
  const d = w === 64;
  const arith = n => make(w,0,0,[n+(d?14:0)],n>=0x92);
  const cmp = n => make(w,0,0x7f,[n+(d?6:0)],true);
  const ne = cmp(0x5c);
  return [
    ...[0x8c,0x8b,0x92,0x93,0x94,0x95,0x91,0x96,0x97].map(arith),
    cmp(0x5b),cmp(0x5d),cmp(0x5f),(x,y)=> ne(x,x)==='1' ? '1' : ne(y,y),
    make(w,0,d?0x7f:0x7e,d?[0xb6,0xbc]:[0xbb,0xbd]),
    ...[0,1,2,3].map(k=>make(w,k<2?0x7f:0x7e,0,[(d?0xb7:0xb2)+k])),
    ...[0,1,4,5].map(k=>make(w,0,k<4?0x7f:0x7e,[0xfc,k+(d?2:0)]))
  ];
}
const table = {32:ops(32),64:ops(64)};
for (const line of fs.readFileSync(0,'utf8').trim().split('\n')) {
  const [w,x,y] = line.split(' ').map(BigInt);
  console.log(table[w].map(f=>f(x,y)).join(' '));
}
