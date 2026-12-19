// Synthetic Wasm fragments passed directly to the SATOR writer. The public
// path additionally requires a canonical intermediate from the source.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { compileSource } from './opera.mjs';

const seed = new WebAssembly.Module(readFileSync(process.argv[2]));
const part = name => readFileSync(new URL('../opera/' + name + '.sator', import.meta.url));
const code = Buffer.concat([part('text'), Buffer.from('\n'), part('ptx64')]);
const writer = new WebAssembly.Module(compileSource(seed, code));

function emit(bytes) {
  const { memory, compile } = new WebAssembly.Instance(writer).exports;
  const words = new Uint32Array(memory.buffer);
  words[0] = bytes.length;
  words.set(bytes, 1);
  const p = compile(0) >>> 0;
  assert.ok(p >= 2097152 && p % 4 === 0 && p < memory.buffer.byteLength);
  const n = words[p / 4];
  assert.ok(n <= 1048576);
  return Buffer.from(words.slice(p / 4 + 1, p / 4 + 1 + n)).toString('ascii');
}

// One function x() -> i32 with the required four scratch locals.
function moduleBytes(body, name = 120) {
  const fn = [4, 1,127, 1,127, 1,127, 1,127, ...body, 11];
  assert.ok(fn.length + 2 < 128);
  return [0,97,115,109, 1,0,0,0, 1,5,1,96,0,1,127, 3,2,1,0, 7,5,1,1,name,0,0,
          10,fn.length + 2,1,fn.length,...fn];
}

let valid = 0;
for (let b = 0; b < 256; ++b) {
  // Choose a fourth byte that needs a fifth byte even for positive zero high bits.
  const input = moduleBytes([0x41, 128, 128, 128, b === 0 ? 192 : 128, b]);
  const wasm = Uint8Array.from(input);
  const ptx = emit(input);
  if (WebAssembly.validate(wasm)) {
    ++valid;
    const value = new WebAssembly.Instance(new WebAssembly.Module(wasm)).exports.x() >>> 0;
    assert.ok(ptx.includes('mov.b64 %s0, ' + value + ';'), 'incorrect i32 value for ' + b);
  } else {
    assert.equal(ptx, '', 'accepted invalid i32.const ending in ' + b);
  }
}
assert.equal(valid, 16);
console.log('synthetic i32.const: 16 values match Wasm, 240 invalid endings rejected');

const one = moduleBytes([0x41, 1]);
const malformed = [
  ...one.map((_, i) => one.slice(0, i)), [...one, 0], moduleBytes([0x41, 1], 59),
  moduleBytes([0x41, 1], 256), moduleBytes([0x20, 4]), moduleBytes([0x10, 1]),
  moduleBytes([0x41, 1, 0x6a]), moduleBytes([0x41, 1, 0x41, 2]),
  moduleBytes([0x41, 1, 0x04, 127, 0x41, 1, 11]), moduleBytes([0x41, 1, 0xfc, 0]),
  moduleBytes([0x41, 1, 0x40, 0]), moduleBytes([0x41, 1, 0x1b]),
];
for (const input of malformed) assert.equal(emit(input), '');
console.log('synthetic malformed Wasm:', malformed.length, 'truncations and invalid records rejected');
