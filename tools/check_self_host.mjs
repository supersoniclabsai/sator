// Synthetic regression cases for the standalone SATOR compiler.
import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { compileSource, runWords } from './opera.mjs';

const load = file => new WebAssembly.Module(readFileSync(file));
const compiler = load('third.wasm');
assert.deepEqual(WebAssembly.Module.imports(compiler), []);
const compile = text => compileSource(compiler, Buffer.from(text), 'main');
const instance = text => new WebAssembly.Instance(new WebAssembly.Module(compile(text))).exports;
const program = body => 'kernel def main(x: U32): U32\n' + body + '\nend\n';

// Same size, different meaning. This also exercises colliding symbol
// hashes ("Aa" and "BB") and branch-local name reuse.
const source = program(`Aa = 0xffffffff
BB = 2
if x == 0
  z = Aa + BB
  return z
else
  z = BB << x
  return z
end`);
const changed = source.replace('BB = 2', 'BB = 3');
assert.notDeepEqual(compile(source), compile(changed));
assert.equal(instance(source).main(0), 1);
assert.equal(instance(changed).main(0), 2);
assert.equal(instance(source.replaceAll('\n', '\r\n')).main(33), 4);

const complex = program(`a = buffer(x, 7)
fill(a)
return select(x == 0 || a[0] == 0, 42, a[x - 1])`) + `
kernel def fill(a: Mut(U32)): Unit
  for i in 0...len(a)
    a[i] = a[i] + fib(i)
  end
end
kernel def fib(i: U32): U32
  if i < 2
    return i
  end
  return fib(i - 1) + fib(i - 2)
end
`;
const {main} = instance(complex);
assert.equal(main(0), 42);
assert.equal(main(10), 41);
assert.equal(instance(program('return select(x == 0, 4, 12 / x)')).main(0), 4);
assert.equal(instance(program('return select(x != 0 && 12 / x > 1, 4, 1)')).main(0), 1);
for (const body of ['a = buffer(1, 0)\nreturn a[x]', 'a = buffer(1, 0)\na[x] = 2\nreturn 0',
                    'return 9 / (x - 1)', 'a = buffer(0xffffffff, 7)\nreturn len(a)']) {
  assert.throws(() => instance(program(body)).main(1), WebAssembly.RuntimeError);
}
const bool = instance('kernel def main(a: Bool): Bool\nreturn !a\nend').main;
assert.equal(bool(0), 1);
assert.throws(() => bool(2), WebAssembly.RuntimeError);

const invalid = [
  'def main(x: U32): U32\nx\nend',
  'kernel def main(x: F64): F64\nreturn x\nend',
  'kernel def main(a: Array(U32)): Array(U32)\nreturn a\nend',
  'kernel def main(a: Array(U32)): Unit\na[0] = 4\nend',
  'kernel def main(x: U32, x: U32): U32\nreturn x\nend',
  program('return 1') + program('return 2'),
  program('return 1') + '\nlaw foo(): Bool\ntrue\nend',
  program('return 1').replace('main', 'other'),
  program('return 1').replace('end', ''),
  program('a = buffer(2, 0)\nf(a, a)\nreturn 0') +
    'kernel def f(a: Array(U32), b: Mut(U32)): Unit\nb[0] = a[0]\nend',
  ...['return 4294967296', 'return 0x100000000', 'return 0x', 'return 1z',
      'return true', 'return x + true', 'return unknown(x)', 'return main()',
      'return main(true)', 'return x\nreturn 0', 'return law',
      'if x == 0\nreturn 2\nend', 'if x == 0\na = 1\nend\nreturn a',
      'for i in 0...x\ni = 0\nend\nreturn 0', 'a = buffer(1, 0)\nb = a\nreturn 1',
      'return ' + '('.repeat(50) + 'x' + ')'.repeat(50)].map(program),
];
for (const text of invalid) assert.throws(() => compile(text), /SATOR rejected/, text);
console.log(`synthetic kernels: mutation, recursion, scopes, lazy branches, arrays, traps, ${invalid.length} rejections passed`);

// This backend was compiled by the third generation. Its input is still
// linked by Rust. Independent Lean verification follows outside this process.
const backend = load('backend.wasm');
assert.deepEqual(WebAssembly.Module.imports(backend), []);
const words = JSON.parse(readFileSync('ripple.json', 'utf8'));
const bytes = runWords(backend, words);
writeFileSync('ripple.wasm', bytes, {flag: 'wx'});
words[4] = 1;
assert.throws(() => runWords(backend, words), /SATOR rejected/);
