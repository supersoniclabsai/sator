// Test-only interpreter for OPERA's PTX subset. Read the printed instructions,
// without consulting the compiler schedule. No CUDA hardware or driver.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { binary64PtxCompiler } from './opera.mjs';

const cv = new DataView(new ArrayBuffer(8));
function bits(x) { cv.setFloat64(0, x); return cv.getBigUint64(0); }
function double(x) { cv.setBigUint64(0, x); return cv.getFloat64(0); }
const word = x => BigInt.asUintN(32, x);
const input = 0x100000000n, output = 0x400000000n;
const width = 7n;

function compute(op, a, b, c) {
  if (op.startsWith('setp.')) {
    const [, pred, type] = op.split('.');
    if (type === 'f64') [a, b] = [double(a), double(b)];
    else assert.ok(type === 'u32' || type === 'u64');
    const tests = {eq: a === b, ne: a !== b, neu: a !== b, lt: a < b, le: a <= b,
                   gt: a > b, ge: a >= b};
    assert.ok(Object.hasOwn(tests, pred));
    return tests[pred];
  }
  switch (op) {
    case 'ld.param.u32': case 'ld.param.u64':
    case 'mov.u32': case 'mov.b64': case 'cvt.u64.u32': return a;
    case 'cvt.u32.u64': return word(a);
    case 'cvt.rn.f64.u64': return bits(Number(a));
    case 'cvt.rzi.u64.f64': return BigInt(Math.trunc(double(a)));
    case 'mad.wide.u32': return a * b + c;
    case 'selp.b64': return c ? a : b;
    case 'add.u32': return word(a + b);
    case 'sub.u32': return word(a - b);
    case 'mul.lo.u32': return word(a * b);
    case 'div.u32': return a / b;
    case 'rem.u32': return a % b;
    case 'and.b32': case 'and.b64': return a & b;
    case 'or.b32': case 'or.b64': return a | b;
    case 'xor.b32': return a ^ b;
    // PTX clamps large shifts. Only an emitted mask can implement wrapping counts.
    case 'shl.b32': return b >= 32n ? 0n : word(a << b);
    case 'shr.u32': return b >= 32n ? 0n : word(a) >> b;
    case 'shl.b64': return BigInt.asUintN(64, a << b);
    case 'shr.u64': return a >> b;
    case 'abs.f64': return bits(Math.abs(double(a)));
    case 'neg.f64': return bits(-double(a));
    case 'sqrt.rn.f64': return bits(Math.sqrt(double(a)));
    case 'add.rn.f64': return bits(double(a) + double(b));
    case 'sub.rn.f64': return bits(double(a) - double(b));
    case 'mul.rn.f64': return bits(double(a) * double(b));
    case 'div.rn.f64': return bits(double(a) / double(b));
    case 'min.f64': return bits(Math.min(double(a), double(b)));
    default: throw new Error('unexpected PTX operation ' + op);
  }
}

function simulate(bytes, rows) {
  const funcs = new Map();
  let body;
  for (const line of bytes.toString('ascii').trim().split('\n')) {
    if (line.endsWith('{')) {
      const name = line.match(/ (f\d+|st_main)\(/)[1];
      assert.ok(!funcs.has(name));
      body = {code: [], labels: new Map(), args: line.match(/%a\d+/g) ?? []};
      funcs.set(name, body);
    } else if (line === '}') body = undefined;
    else if (line.startsWith('.')) continue;
    else if (line.endsWith(':')) body.labels.set(line.slice(0, -1), body.code.length);
    else {
      assert.ok(line.endsWith(';'));
      body.code.push(line.slice(0, -1).split(/[ (),]+/).filter(Boolean));
    }
  }
  const n = BigInt(rows.length);
  const memory = new Map();
  rows.forEach((row, i) => row.forEach((x, j) =>
    memory.set(input + 8n * (BigInt(j) * n + BigInt(i)), x)));
  const results = new Map();
  let fuel = 2000000;
  function run(name, values, regs = new Map()) {
    const {code, labels, args} = funcs.get(name);
    assert.equal(args.length, values.length);
    args.forEach((arg, i) => regs.set(arg, values[i]));
    const read = key => {
      if (regs.has(key)) return regs.get(key);
      if (key.startsWith('%')) throw new Error('uninitialized ' + key);
      return BigInt(key.replace(/^0d/, '0x'));
    };
    for (let pc = 0; pc < code.length;) {
      assert.ok(--fuel > 0);
      let ins = code[pc++];
      if (ins[0] === '@%p') {
        if (!read('%p')) continue;
        ins = ins.slice(1);
      }
      const [op, dst, ...xs] = ins;
      if (op === 'ret') return name === 'st_main' ? undefined : read('%r');
      if (op === 'trap') throw new Error('PTX trap');
      if (op === 'bra') {
        assert.ok(labels.has(dst));
        pc = labels.get(dst);
      } else if (op === 'call') {
        regs.set(dst, run(xs[0], xs.slice(1).map(read)));
      } else if (op === 'ld.global.b64') {
        const addr = read(xs[0].slice(1, -1));
        assert.ok(memory.has(addr));
        regs.set(dst, memory.get(addr));
      } else if (op === 'st.global.b64') {
        const addr = read(dst.slice(1, -1));
        assert.equal(addr, output + 8n * lane);
        assert.ok(lane < n && !results.has(lane));
        results.set(lane, read(xs[0]));
      } else {
        regs.set(dst, compute(op, ...xs.map(read)));
      }
    }
    throw new Error('missing ret');
  }
  let lane = 0n;
  for (; lane < n + width; ++lane) {
    const params = new Map([['[count]', n], ['[inputs]', input], ['[outputs]', output],
                            ['%ctaid.x', lane / width], ['%tid.x', lane % width], ['%ntid.x', width]]);
    run('st_main', [], params);
  }
  assert.equal(results.size, rows.length);
  return rows.map((_, i) => results.get(BigInt(i)));
}

const compile = binary64PtxCompiler(new WebAssembly.Module(readFileSync(process.argv[2])));
function compare(label, source, rows, types, result) {
  const {wasm, bytes} = compile(Buffer.from(source), 'main');
  const {main} = new WebAssembly.Instance(new WebAssembly.Module(wasm)).exports;
  const expected = rows.map(row => {
    const value = main(...row.map((x, i) => types[i] === 'd' ? double(x) : Number(x)));
    return result === 'd' ? bits(value) : BigInt(value >>> 0);
  });
  assert.deepEqual(simulate(bytes, rows), expected);
  assert.deepEqual(simulate(bytes, []), []);
  console.log('synthetic batch, simulated PTX vs Wasm:', label, rows.length, 'active, 7 masked, empty batch');
  return bytes;
}

const tree = readFileSync(new URL('../examples/checked64/tree.sator', import.meta.url));
compare('tree', tree, [0,1,2,3,8,17,33,257].map(n => [BigInt(n), bits(1.0000000000000002)]), 'wd', 'd');
compare('no arguments', 'kernel def main(): F64\n  return one()\nend\nkernel def one(): F64\n  return 1.0f64\nend\n',
        [[], []], '', 'd');

const values = [0, -0, 1, -1, 1.0000000000000002, 0.5, 1e-300, Number.MIN_VALUE, 2 ** -1022,
                4294967295, 4294967296, -23.75, Number.MAX_VALUE, Infinity, -Infinity, NaN];
const rows = [];
for (const x of values) for (const y of values) for (const b of [0n, 1n]) {
  rows.push([bits(x), bits(y), word(bits(x) >> 32n), word(bits(y)), b]);
}
const arithmetic = `kernel def main(x: F64, y: F64, a: U32, b: U32, flip: Bool): F64
  v = (a + b) * 17
  w = ((a - b) ^ (b & a)) | v
  i = (w % 11) + (w / 11)
  j = word(x)
  z = as_double(bits_lo(y), bits_hi(y))
  s = sqrt(abs(z)) / double(i + 1)
  if flip && (x != y || x <= z)
    return min(x, y) + max(s, -z)
  else
    return select(j == 0, 0.0f64, double(j))
  end
end
`;
compare('mixed arithmetic', arithmetic, rows, 'ddwww', 'd');
const choice = `kernel def main(x: F64, y: F64): F64
  return max(x, y)
end
`;
compare('signed zero and NaN', choice, rows.filter(r => r[4]).map(r => r.slice(0, 2)), 'dd', 'd');
const decimal = readFileSync(new URL('../examples/decimal64/main.sator', import.meta.url));
compare('direct decimal precision', decimal, rows.filter(r => r[4]).map(r => r.slice(0, 2)), 'dd', 'd');
const guard = `kernel def main(n: U32, b: Bool): U32
  if !b
    return 0
  else
    return min(n, 4294967295) / n
  end
end
`;
const checked = compare('guards', guard, [[0n, 0n], [4294967295n, 1n]], 'ww', 'w');
for (const row of [[0n, 1n], [1n, 2n], [1n << 32n, 1n]]) {
  assert.throws(() => simulate(checked, [row]), /PTX trap/);
}
console.log('synthetic simulated traps: division by zero, non-Boolean, high word');

const locals = readFileSync(new URL('../examples/locals64/main.sator', import.meta.url));
compare('reused F64 locals', locals, rows.filter(r => r[4]).map(r => r.slice(0, 2)), 'dd', 'd');

const rotate = readFileSync(new URL('../examples/shifts64/main.sator', import.meta.url));
const counts = [0n, 1n, 7n, 15n, 30n, 31n, 32n, 33n, 63n, 64n, 65n, 0xffffffffn];
const shifts = values.flatMap(x => counts.map(n => [bits(x), n]));
const shifted = compare('word shifts', rotate, shifts, 'dw', 'w');
// A missing mask should be observable even if the machine code still parses.
const unmasked = Buffer.from(shifted.toString('ascii').replaceAll('and.b32 %v, %v, 31;\n', ''));
assert.notDeepEqual(simulate(unmasked, shifts), simulate(shifted, shifts));
console.log('synthetic PTX missing shift-count masks changes the result');
