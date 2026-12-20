// File host for the self-hosting compiler. The SATOR driver chooses each
// source and product. Never run a compiler image supplied for verification.
import { closeSync, openSync, readFileSync, readSync, writeFileSync } from 'node:fs';
import { compileSource, invoke, runWords } from './opera.mjs';

function seed([wasm, source, option, output, ...extra]) {
  if (!wasm || !source || option !== '-o' || !output || extra.length) {
    throw new Error('usage: native.mjs --seed SEED.wasm SOURCE.sator -o OPERA.wasm');
  }
  const compiler = readFileSync(new URL('../opera/compiler.sator', import.meta.url));
  const tiny = new WebAssembly.Module(readFileSync(wasm));
  const large = new WebAssembly.Module(compileSource(tiny, compiler, 'compile_large'));
  const input = Buffer.concat([Buffer.from([7]), Buffer.from('compile'), readFileSync(source)]);
  const bytes = runWords(large, input, 'compile_large');
  writeFileSync(output, bytes, {flag: 'wx'});
}

function native([file, ...args]) {
  if (!file) throw new Error('usage: native.mjs OPERA.wasm COMMAND ...');
  const module = new WebAssembly.Module(readFileSync(file));
  const argv = Buffer.from(args.map(s => s + '\0').join(''));
  if (argv.length >= 65536) throw new Error('argument list too long');
  const words = new Uint32Array(524288);
  words[0] = argv.length;
  words.set(argv, 1);
  let n = 1 + argv.length;
  const plan = invoke(module, 'compile', words.subarray(0, n));
  if (plan.length !== 202 || plan[137] > 64) throw new Error('invalid file plan');
  const chunk = Buffer.alloc(16384);
  for (let i = 0; i < plan[137]; ++i) {
    if (i || plan[0] === 13) words[n++] = plan[0] === 13 ? 256 : 10;
    if (n >= words.length) throw new Error('source too large');
    const fd = openSync(args[plan[138 + i]], 'r');
    try {
      let count;
      while ((count = readSync(fd, chunk)) !== 0) {
        if (n + count >= words.length) throw new Error('source too large');
        words.set(chunk.subarray(0, count), n);
        n += count;
      }
    } finally {
      closeSync(fd);
    }
  }
  if (!plan[137]) words[n++] = 10;
  if (n === argv.length + 1) throw new Error('empty source');
  const result = invoke(module, 'compile', words.subarray(0, n));
  if (plan[0] === 13 && result.length === 1 && result[0] === 256) return;
  if (result.some(x => x > 255)) throw new Error('invalid output byte');
  if (plan[0] === 3) return;
  const bytes = Buffer.from(result);
  if (plan[2]) writeFileSync(args[plan[2]], bytes, {flag: 'wx', mode: plan[6] ? 0o755 : 0o644});
  else process.stdout.write(bytes);
}

try {
  const args = process.argv.slice(2);
  if (args[0] === '--seed') seed(args.slice(1));
  else native(args);
} catch (e) {
  console.error('OPERA: ' + e.message);
  process.exitCode = 1;
}
