// Synthetic kernel. Exercise the same helpers reviewed by KernelHeap
// and KernelFill in an actual Wasm engine, using fresh linear memory.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { compileSource } from './opera.mjs';

const compiler = new WebAssembly.Module(readFileSync(process.argv[2]));
const program = Buffer.from(`kernel def main(n: U32, initial: U32): Array(U32)
  return buffer(n, initial)
end
`);
const module = new WebAssembly.Module(compileSource(compiler, program, 'main'));
const start = 2 ** 21;
const end = 2 ** 25;
const capacity = (end - start) / 4 - 1;
let checked = 0;

function verify(view, ptr, n, value) {
  assert.equal(view.getUint32(ptr, true), n);
  for (let i = 0; i < n; ++i) {
    const observed = view.getUint32(ptr + 4 * (i + 1), true);
    if (observed !== value) assert.fail({ message: 'bad fill at index ' + i, actual: observed, expected: value });
  }
  checked += n;
}

for (const value of [0, 0x80000001]) {
  const { main, memory } = new WebAssembly.Instance(module).exports;
  const view = new DataView(memory.buffer);
  assert.equal(view.byteLength, end);
  view.setUint32(start - 4, 0xa5a55a5a, true);
  assert.throws(() => main(0xffffffff, value), WebAssembly.RuntimeError);
  assert.throws(() => main(capacity + 1, value), WebAssembly.RuntimeError);
  assert.equal(main(capacity, value), start);
  assert.throws(() => main(0, 0), WebAssembly.RuntimeError);
  assert.equal(view.getUint32(start - 4, true), 0xa5a55a5a);
  verify(view, start, capacity, value);
}
const { main, memory } = new WebAssembly.Instance(module).exports;
const view = new DataView(memory.buffer);
const vectors = [];
let next = start;
for (const [n, value] of [[0, 7], [1, 0xffffffff], [129, 0], [257, 42], [1024, 0xaaaaaaaa]]) {
  const ptr = main(n, value);
  assert.equal(ptr, next);
  next += (n + 1) * 4;
  vectors.push([ptr, n, value]);
}
for (const [ptr, n, value] of vectors) verify(view, ptr, n, value);
assert.equal(view.getUint32(next, true), 0);
console.log('synthetic Wasm heap:', checked, 'elements checked, 7 vectors, 6 expected traps');

// Synthetic kernel mirroring the interleaved allocations in KernelLinearCases.
// The third allocation happens after the copy and must preserve both vectors.
const interleaved = Buffer.from(`kernel def main(x: U32): Array(U32)
  first = buffer(2, 7)
  first[1] = x
  second = buffer(1, 0)
  second[0] = first[1]
  third = buffer(1, first[0])
  return third
end
`);
const mixed = new WebAssembly.Module(compileSource(compiler, interleaved, 'main'));
const instance = new WebAssembly.Instance(mixed).exports;
const heap = new DataView(instance.memory.buffer);
for (const [i, x] of [42, 0xffffffff, 0].entries()) {
  const base = start + 28 * i;
  assert.equal(instance.main(x), base + 20);
  const expected = [2, 7, x, 1, x, 1, 7, 0];
  for (const [j, word] of expected.entries()) assert.equal(heap.getUint32(base + 4 * j, true), word);
}
console.log('synthetic Wasm interleaved stores and allocations: 3 calls, 9 vectors');
