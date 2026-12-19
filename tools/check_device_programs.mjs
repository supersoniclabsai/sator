// Deterministic synthetic scalar programs with dead and shared results.
// Rust supplies a comparison file, not the TENET acceptance decision.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { scalarCompiler } from './opera.mjs';

const [tenet, compiler] = process.argv.slice(2);
const seed = new WebAssembly.Module(readFileSync(compiler));
const ptx = scalarCompiler(seed, true, 'ptx');
const rtl = scalarCompiler(seed, true, 'verilog');
let state = 271828;

function pick(items) {
  state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
  return items[Math.floor(state / 4294967296 * items.length)];
}

function program() {
  const vars = ['x', 'y', 'z'];
  const x = pick(vars), y = pick(vars);
  const cmp = pick(['==', '!=', '<', '<=', '>', '>=']);
  const ops = ['+', '-', '*', '&', '|', '^'];
  const op1 = pick(ops), op2 = pick(ops);
  const a = pick([...vars, x]), b = pick(['y', 'x', y, 'z']);
  const result = pick(['r', 'if flag\n    r\n  else\n    y\n  end',
    'if ok\n    t\n  else\n    r\n  end', 'r + u', '(u + r) ^ z']);
  return Buffer.from(`def main(x: U32, y: U32, z: U32, flag: Bool): U32
  ok = ${x} ${cmp} ${y}
  t = if ok
    ${a}
  else
    ${b}
  end
  u = t * z
  s = ${pick(['u + x', 'x + u', 'u + u', 'z + u', 'u - x'])}
  r = (s ${op1} t) ${op2} ${pick(['4294967295', '0', 'x', 'z', 't'])}
  ${result}
end
`);
}

const tmp = mkdtempSync(join(tmpdir(), 'opera-programs-'));
const source = join(tmp, 'input.sator');
const instructions = ['min.u32', 'max.u32', 'mad.lo.u32', 'selp.b32'];
const counts = [0, 0, 0, 0];
try {
  for (let i = 0; i < 320; i++) {
    const src = program();
    const dir = join(tmp, 'ref-' + i);
    writeFileSync(source, src);
    execFileSync(tenet, ['evidence', source, '--no-opt', '-o', dir], { timeout: 30000 });
    const gpu = ptx(src, 'main'), circuit = rtl(src, 'main');
    const where = 'synthetic case ' + i + '\n' + src;
    assert.deepEqual(gpu.mir, circuit.mir, where);
    assert.deepEqual(gpu.bytes, readFileSync(join(dir, 'module.ptx')), 'PTX ' + where);
    assert.deepEqual(circuit.bytes, readFileSync(join(dir, 'module.v')), 'Verilog ' + where);
    instructions.forEach((op, j) => { if (gpu.bytes.includes(op)) counts[j]++; });
  }
  assert.ok(counts.every(n => n > 0));
  console.log('synthetic seed 271828: 320 programs, 640 Rust/SATOR byte comparisons passed');
  console.log('synthetic programs with min, max, mad, selp:', counts);
} finally {
  rmSync(tmp, { recursive: true });
}
