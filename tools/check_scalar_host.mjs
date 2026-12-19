// Run before producing any Rust evidence. Persist the actual source-derived
// MIR and module for independent comparison and Lean review.
import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { scalarCompiler } from './opera.mjs';

const lower = scalarCompiler(new WebAssembly.Module(readFileSync('second.wasm')));
for (const name of ['ripple', 'decide_lt', 'disjoint']) {
  const path = name === 'ripple' ? '../examples/adder/ripple.sator' : '../opera/comparison.sator';
  const { mir, bytes } = lower(readFileSync(new URL(path, import.meta.url)), name);
  writeFileSync(name + '.json', JSON.stringify([...mir]), {flag: 'wx'});
  writeFileSync(name + '.wasm', bytes, {flag: 'wx'});
}

// Synthetic scalar programs. Exercise all 32 widths and every legal shift
// distance, including the high bit. JS bit operations use signed i32.
const compile = source => lower(Buffer.from(source), 'main').bytes;
const run = source => new WebAssembly.Instance(new WebAssembly.Module(compile(source))).exports.main;
let total = 0;
for (let n = 1; n <= 32; ++n) {
  const mask = 0xffffffff >>> (32 - n);
  const type = 'U' + n;
  for (let k = 0; k < n; ++k) {
    const f = run(`def main(x: ${type}): ${type}
  a = x + 1
  b = a >> ${k}
  c = a << ${k}
  b ^ c
end`);
    for (const x of [0, 1, 0x80000000, 0xfffffffe, 0xffffffff, 0x55555555, 0xaaaaaaaa]) {
      const a = ((x & mask) + 1) & mask;
      assert.equal(f(x) >>> 0, (((a >>> k) ^ (a << k)) & mask) >>> 0);
      ++total;
    }
  }
}
const choice = run('def main(x: Bool): U3\nif x\n7\nelse\n0\nend\nend');
assert.equal(choice(0), 0);
assert.equal(choice(1), 7);
assert.throws(() => choice(2), WebAssembly.RuntimeError);
const invalid = [
  'def main(x: U3): U3\nx + 8\nend',
  'def main(x: U3): U3\nx << 3\nend',
  'def main(x: U3): U3\nx >> x\nend',
  'def main(x: U3): U3\nx >> 1 + 1\nend',
  'def main(x: U33): U32\nx\nend',
  'def main(x: U03): U32\nx\nend',
  'def main(U2: U32): U32\nU2\nend',
  'def main(x: Bool): U32\nU32(x)\nend',
  'def main(x: U32): Bool\nx < 1 == true\nend',
  'def main(x: U32): U32\nx = 2\nx\nend',
  'def main(): U32\n0x10\nend',
  'def main(): U32\n3\nend\nlaw test(): Bool\ntrue\nend',
  'def main(): U32\n3\nend\ndef unused(): U32\nfalse\nend',
  'def f(): U32\n3\nend\ndef main(): U32\nf()\nend',
];
for (const text of invalid) assert.throws(() => compile(text), /SATOR rejected/, text);
console.log(`synthetic scalars: ${total} width and shift checks, Bool guard and ${invalid.length} rejections passed`);
