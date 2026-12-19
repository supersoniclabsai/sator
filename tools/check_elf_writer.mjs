// Synthetic raw MIR vectors for the reviewed SATOR writer. Never execute
// an ELF from these vectors. Rejection must be an empty vector, not a trap.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const writer = new WebAssembly.Module(readFileSync(process.argv[2]));
function emit(words) {
  const { memory, compile } = new WebAssembly.Instance(writer).exports;
  const view = new DataView(memory.buffer);
  view.setUint32(0, words.length, true);
  words.forEach((w, i) => view.setUint32(4 + 4 * i, w, true));
  const p = compile(0) >>> 0;
  assert.ok(p >= 2097152 && p % 4 === 0);
  const size = view.getUint32(p, true);
  assert.ok(size < 37898);
  const file = Buffer.alloc(size);
  for (let i = 0; i < size; ++i) {
    const byte = view.getUint32(p + 4 + 4 * i, true);
    assert.ok(byte <= 255);
    file[i] = byte;
  }
  return file;
}

function vector(types, records, result, out = 0) {
  return [1, types.length, records.length, result, out, 120, ...types, ...records.flat()];
}
const limit = Array(1005).fill([2, 0, 1, 2]);
const full = emit(vector([1, 0, 0], limit, 1));
assert.equal(full.length, 176 + 27 + 88 + 2 * 79 + 1005 * 30 + 7 + 81);
assert.equal(full.readUInt32LE(96), full.length);
assert.equal(full.readUInt32LE(104), full.length);
assert.equal(full.readUInt32LE(182), 4032);
assert.equal(emit(vector(Array(127).fill(1), [], 0, 1)).length, 176 + 27 + 127 * 88 + 7 + 81);
const invalid = [
  [], [1, 0, 0, 0, 0], vector([], [], 0), vector([2], [], 0),
  vector([0], [], 0, 1), vector([0], [], 1),
  vector([1, 0, 0], [...limit, [2, 0, 1, 2]], 1), vector(Array(128).fill(0), [], 0),
  vector([0], [[3, 0, 1, 0]], 1), vector([1], [[3, 0, 0, 0]], 1, 1),
  vector([0], [[2, 0, 0, 0]], 1), vector([1, 0], [[2, 0, 0, 1]], 2),
  vector([1, 0], [[2, 0, 1, 2]], 2), vector([], [[1, 2, 0, 0]], 0, 1),
  vector([0], [[3, 0, 0, 1]], 1), vector([0], [[15, 0, 0, 0]], 1),
  vector([1, 0], [[9, 0, 1, 0]], 2, 1), [...vector([0], [], 0), 0],
];
for (const v of invalid) assert.equal(emit(v).length, 0);
console.log('synthetic ELF writer: 1008 slots, 127 arguments,', invalid.length, 'invalid vectors rejected');
