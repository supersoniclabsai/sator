// Host for the standalone SATOR compiler. No source parser, code generator
// or subprocess. Use a fresh instance for each request (bump allocator).
import { existsSync, readFileSync, realpathSync, writeFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

export function invoke(module, entry, words) {
  const { memory, [entry]: compile } = new WebAssembly.Instance(module, {}).exports;
  if (!(memory instanceof WebAssembly.Memory) || typeof compile !== 'function') {
    throw new Error(`expected exports memory and ${entry}`);
  }
  if (words.length >= 524288) throw new Error('request exceeds input region');
  const data = new DataView(memory.buffer);
  data.setUint32(0, words.length, true);
  for (let i = 0; i < words.length; ++i) data.setUint32(4 + i * 4, words[i], true);
  const ptr = compile(0) >>> 0;
  if (ptr < 2097152 || ptr % 4 || ptr > data.byteLength - 4) {
    throw new Error('invalid result pointer');
  }
  const n = data.getUint32(ptr, true);
  if (!n) throw new Error('SATOR rejected input (invalid, unsupported or over limit)');
  if (n > (data.byteLength - ptr - 4) / 4) throw new Error('invalid result size');
  const result = new Uint32Array(n);
  for (let i = 0; i < n; ++i) result[i] = data.getUint32(ptr + 4 + 4 * i, true);
  return result;
}

function outputBytes(module, words, entry) {
  const result = invoke(module, entry, words);
  const n = result.length;
  const bytes = Buffer.alloc(n);
  for (let i = 0; i < n; ++i) {
    const byte = result[i];
    if (byte > 255) throw new Error('invalid result byte');
    bytes[i] = byte;
  }
  return bytes;
}

export function runWords(module, words, entry = 'compile') {
  const bytes = outputBytes(module, words, entry);
  if (!WebAssembly.validate(bytes)) throw new Error('invalid Wasm output');
  return bytes;
}

function request(source, entry) {
  const name = Buffer.from(entry);
  if (name.length > 128 || name.length + source.length + 1 > 131072) {
    throw new Error('oversize entry or source');
  }
  return [name.length, ...name, ...source];
}

export function compileSource(module, source, entry = 'compile') {
  return runWords(module, request(source, entry));
}

// Portable compiler entries emit device bytes directly. The RTL64
// entry emits just the wrapper and ROM. Link the fixed RTL library
// separately, or select --portable --binary64 --verilog below.
export function portableSource(module, source, entry) {
  if (!/^(elf|ptx|rtl)(64)?:/.test(entry)) return compileSource(module, source, entry);
  const bytes = outputBytes(module, request(source, entry), 'compile');
  if (entry.startsWith('elf') && (bytes.length < 176 || bytes.readUInt32BE() !== 0x7f454c46)) {
    throw new Error('invalid ELF output');
  }
  return bytes;
}

const read = file => readFileSync(new URL('../opera/' + file, import.meta.url));

export function binary64Compiler(module) {
  const source = Buffer.concat([read('compiler.sator'), Buffer.from('\n'), read('float.sator')]);
  const reader = new WebAssembly.Module(compileSource(module, source, 'lower64'));
  return (text, entry) => runWords(reader, request(text, entry), 'lower64');
}

function binary64DeviceCompiler(module, target) {
  const lower = binary64Compiler(module);
  const common = [read('text.sator'), Buffer.from('\n')];
  if (target === 'elf') common.push(read('rtl64.sator'), Buffer.from('\n'));
  const backend = Buffer.concat([...common, read(target + '64.sator')]);
  const method = target === 'elf' ? 'executable' : 'compile';
  const writer = new WebAssembly.Module(compileSource(module, backend, method));
  return (text, entry) => {
    const wasm = lower(text, entry);
    const image = outputBytes(writer, wasm, method);
    const bytes = target === 'rtl' ? Buffer.concat([image, read('fpu64.v'), read('rtl64.v')]) : image;
    return { wasm, bytes };
  };
}

export const binary64PtxCompiler = module => binary64DeviceCompiler(module, 'ptx');
export const binary64VerilogCompiler = module => binary64DeviceCompiler(module, 'rtl');

// The scalar reader passes its complete MIR vector to the writer unchanged.
export function scalarCompiler(module, linked = false, target = false) {
  const elf = target === true || target === 'elf';
  const device = target === 'verilog' || target === 'ptx';
  if (target && !elf && !device) throw new Error('unsupported scalar target');
  if (device && !linked) throw new Error('device output requires linked scalar input');
  if (elf && !linked) throw new Error('ELF requires linked scalar input');
  const readerEntry = linked ? 'lower_linked' : 'lower';
  const source = Buffer.concat([read('compiler.sator'), Buffer.from('\n'), read('scalar.sator')]);
  const reader = new WebAssembly.Module(compileSource(module, source, readerEntry));
  const backend = device
    ? Buffer.concat([read('text.sator'), Buffer.from('\n'), read(target + '.sator')])
    : read(elf ? 'linux.sator' : 'wasm.sator');
  const writer = new WebAssembly.Module(compileSource(module, backend));
  return (text, entry) => {
    const mir = invoke(reader, readerEntry, request(text, entry));
    if (!target) return { mir, bytes: runWords(writer, mir) };
    const bytes = outputBytes(writer, mir, 'compile');
    if (elf && (bytes.length < 176 || bytes.readUInt32BE() !== 0x7f454c46)) throw new Error('invalid ELF output');
    return { mir, bytes };
  };
}

// Older Node versions lack import.meta.main. Resolve symlinked parent
// directories such as /var on macOS before comparing file URLs.
const isMain = import.meta.main ?? (process.argv[1] && existsSync(process.argv[1]) &&
  import.meta.url === pathToFileURL(realpathSync(process.argv[1])).href);
if (isMain) {
  try {
    const [compiler, file, ...args] = process.argv.slice(2);
    const portable = args[0] === '--portable';
    if (portable) args.shift();
    const pair = args.slice(0, 2);
    const device = pair.includes('--binary64') && pair.find(x => ['--ptx', '--verilog', '--elf'].includes(x));
    if (device) args.splice(0, 2, '--binary64');
    const target = ['--elf', '--verilog', '--ptx'].includes(args[0]) && args[0].slice(2);
    const linked = !!target || args[0] === '--linked';
    const scalar = linked || args[0] === '--scalar';
    const binary64 = args[0] === '--binary64';
    if (scalar || binary64) args.shift();
    const entry = args[0] === '--entry' ? args.splice(0, 2)[1] : scalar || binary64 ? 'main' : 'compile';
    if ((portable && !linked && !binary64) || !compiler || !file?.endsWith('.sator') || !entry || args.length !== 2 || args[0] !== '-o') {
      throw new Error('usage: node tools/opera.mjs compiler.wasm file.sator [--portable] [--scalar|--linked|--elf|--verilog|--ptx|--binary64 [--ptx|--verilog|--elf]] [--entry name] -o output');
    }
    const module = new WebAssembly.Module(readFileSync(compiler));
    const source = readFileSync(file);
    let bytes;
    if (portable) {
      const kind = device ? device.slice(2) : target;
      const tag = kind ? (kind === 'verilog' ? 'rtl' : kind) + (binary64 ? '64' : '')
                       : binary64 ? 'binary64' : 'scalar';
      bytes = portableSource(module, source, tag + ':' + entry);
      if (tag === 'rtl64') bytes = Buffer.concat([bytes, read('fpu64.v'), read('rtl64.v')]);
    } else {
      if (scalar) bytes = scalarCompiler(module, linked, target)(source, entry).bytes;
      else if (device) {
        const kind = device === '--verilog' ? 'rtl' : device.slice(2);
        bytes = binary64DeviceCompiler(module, kind)(source, entry).bytes;
      } else if (binary64) bytes = binary64Compiler(module)(source, entry);
      else bytes = portableSource(module, source, entry);
    }
    writeFileSync(args[1], bytes, {flag: 'wx'});
    console.log(`wrote ${args[1]} (${bytes.length} bytes)`);
  } catch (e) {
    console.error(`opera: ${e.message}`);
    process.exitCode = 1;
  }
}
