// Synthetic tests for the standalone cross-function scalar linker.
import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { compileSource, scalarCompiler } from './opera.mjs';

const read = file => readFileSync(new URL('../' + file, import.meta.url));
const compiler = new WebAssembly.Module(readFileSync('second.wasm'));
const reader = Buffer.concat([read('opera/compiler.sator'), Buffer.from('\n'), read('opera/scalar.sator')]);
writeFileSync('reader.wasm', compileSource(compiler, reader, 'lower_linked'), { flag: 'wx' });
const lower = scalarCompiler(compiler, true);
const { mir, bytes } = lower(read('examples/linked/main.sator'), 'main');
assert.deepEqual([...mir.slice(0, 5)], [4, 3, 39, 41, 0]);
writeFileSync('main.wasm', bytes, { flag: 'wx' });
const { main } = new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports;
let total = 0;
for (let x = 0; x < 16; ++x) {
  for (let y = 0; y < 16; ++y) {
    for (let flag = 0; flag <= 1; ++flag) {
      assert.equal(main(x, y, flag), (x + y + (flag ? 2 : 1)) & 15);
      ++total;
    }
  }
}
assert.throws(() => main(0, 0, 2), WebAssembly.RuntimeError);
console.log('synthetic linked scalar', total, 'cases and Bool guard passed');

const compile = text => lower(Buffer.from(text), 'main');
const run = text => new WebAssembly.Instance(new WebAssembly.Module(compile(text).bytes)).exports.main;
const runNested = run(`def main(x: U32): U32
  t = pair(x, pair(x, one()))
  pair(t, t)
end
def pair(x: U32, t: U32): U32
  x * 3 + t
end
def one(): U32
  1
end`);
for (const x of [0, 1, 2, 0x80000000, 0xffffffff]) {
  assert.equal(runNested(x) >>> 0, (4 * (6 * x + 1)) >>> 0);
}
const invalid = [
  'def main(): U32\nmain()\nend',
  'def main(): U32\nf()\nend\ndef f(): U32\nmain()\nend',
  'def main(): U32\n1\nend\ndef bad(): U32\nbad()\nend',
  'def main(x: U32): U32\nf()\nend\ndef f(): U32\nx\nend',
  'def main(): U32\nf(1)\nend\ndef f(): U32\n1\nend',
  'def main(): U32\nf()\nend\ndef f(x: U32): U32\nx\nend',
  'def main(): U32\nf(true)\nend\ndef f(x: U32): U32\nx\nend',
  'def main(): U4\nf(16)\nend\ndef f(x: U4): U4\nx\nend',
  'def main(): U32\nmissing(1)\nend',
  'def main(): U32\n1\nend\ndef f(x: U32, x: U32): U32\nx\nend',
];
for (const text of invalid) assert.throws(() => compile(text), /SATOR rejected/, text);
console.log('synthetic nested calls and', invalid.length, 'linker rejections passed');
