// Synthetic raw scalar MIR. Both writers must reject malformed records
// before interpolation, including a dropped instruction or a bad name.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const seed = new WebAssembly.Module(readFileSync(process.argv[2]));
import { compileSource } from './opera.mjs';
const source = name => readFileSync(new URL('../opera/' + name + '.sator', import.meta.url));

function emit(module, words) {
  const { memory, compile } = new WebAssembly.Instance(module).exports;
  const view = new DataView(memory.buffer);
  view.setUint32(0, words.length, true);
  words.forEach((w, i) => view.setUint32(4 + 4 * i, w, true));
  const p = compile(0) >>> 0;
  assert.ok(p >= 2097152 && p % 4 === 0);
  const n = view.getUint32(p, true);
  assert.ok(n <= 1024 + 128 * 1008);
  const bytes = Buffer.alloc(n);
  for (let i = 0; i < n; i++) {
    const byte = view.getUint32(p + 4 + 4 * i, true);
    assert.ok(byte === 10 || (32 <= byte && byte <= 126));
    bytes[i] = byte;
  }
  return bytes.toString('ascii');
}

const vector = (params, ops, result, type = 0, name = 'x') =>
  [name.length, params.length, ops.length, result, type, ...Buffer.from(name), ...params, ...ops.flat()];
const invalid = [
  [], [128, 0, 0, 0, 0], vector([], [], 0), vector([2], [], 0), vector([0], [], 0, 1),
  vector([0], [], 1), vector([1], [[3, 0, 0, 0]], 1), vector([0], [[0, 3, 4, 0]], 0),
  vector([0], [[2, 0, 0, 0]], 1), vector([1, 0], [[2, 0, 1, 0]], 2),
  vector([1], [[1, 2, 0, 0]], 0, 1), vector([0], [[4, 0, 1, 0]], 1),
  vector([0], [[15, 0, 0, 0]], 0), vector([0], [[3, 0, 0, 1]], 0),
  vector(Array(128).fill(0), [], 0), vector([0], Array(1008).fill([3,0,0,0]), 0),
  ...['', '0x', 'a;b', 'a\nb', 'x'.repeat(129)].map(name => vector([0], [], 0, 0, name)),
];
for (const target of ['verilog', 'ptx']) {
  const code = Buffer.concat([source('text'), Buffer.from('\n'), source(target)]);
  const module = new WebAssembly.Module(compileSource(seed, code));
  for (const bad of invalid) assert.equal(emit(module, bad), '');
  const chain = Array.from({length: 1007}, (_, i) => [3, i, 0, 0]);
  const full = emit(module, vector([0], chain, 1007, 0, 'x'.repeat(128)));
  assert.ok(full.includes('v1007'));
  const bools = emit(module, vector(Array(127).fill(1), [], 0, 1));
  assert.ok(bools.includes('v126'));
  if (target === 'ptx') {
    assert.equal(bools.match(/@%p trap;/g).length, 32);
    // The product has a second consumer, so the mad cannot erase its producer.
    const shared = emit(module, vector([0,0], [[5,0,1,0], [3,2,1,0], [4,3,2,0]], 4));
    assert.ok(shared.includes('mul.lo.u32 %v2') && shared.includes('mad.lo.u32 %v3'));
    const flag = emit(module, vector([0,0], [[9,0,1,0], [2,2,0,1], [2,2,3,0]], 4));
    assert.ok(flag.includes('selp.b32 %v2, 1, 0, %p;') && flag.includes('setp.eq.u32 %p, %v2, 1;'));
  }
  console.log('synthetic', target, '1008 slots, 127 Bool inputs,', invalid.length, 'invalid vectors rejected');
}
