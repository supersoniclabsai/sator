// node tools/check_tensor_wasm.mjs module.wasm [entry] [layout.json]
// Read one native --raw payload from stdin. Only the checked result goes to
// stdout. The optional JSON file describes {element_bytes, inputs, output},
// where each shape is [rows, cols]. scratch_words can be checked as well.
import assert from "node:assert/strict"
import { readFileSync } from "node:fs"

function checkModule(bytes, entry, layout) {
  const module = new WebAssembly.Module(bytes)
  assert.deepEqual(WebAssembly.Module.imports(module), [], "unexpected Wasm import")
  const api = new WebAssembly.Instance(module).exports
  const name = entry === undefined
    ? Object.keys(api).find(x => x.startsWith("st_tensor_"))
    : "st_tensor_" + entry
  assert.equal(typeof api.run, "function")
  assert.equal(api.run.length, 1, "run requires one byte count")
  assert.equal(api[name], api.run, "missing or incorrect method alias")
  const names = ["memory", "run", name]

  function field(key) {
    const g = api[key]
    names.push(key)
    assert.ok(g instanceof WebAssembly.Global, "missing " + key)
    const n = g.value
    assert.ok(Number.isInteger(n) && n === (n | 0), "invalid i32 for " + key)
    assert.throws(() => { g.value = n }, TypeError, "mutable " + key)
    return n >>> 0
  }

  const width = field("element_bytes")
  assert.ok(width === 4 || width === 8, "invalid tensor element width")
  function shape(label) {
    const rows = field(label + "_rows")
    const cols = field(label + "_cols")
    assert.ok(rows && cols && rows * cols <= 2 ** 24, "invalid " + label + " shape")
    return [rows, cols]
  }
  const count = field("input_count")
  assert.ok(count >= 1 && count <= 4096, "invalid input count")
  const inputs = []
  let size = 0
  for (let i = 0; i < count; ++i) {
    const key = "input" + i
    assert.equal(field(key + "_offset"), size, "noncontiguous " + key)
    const [rows, cols] = shape(key)
    inputs.push([rows, cols])
    size += rows * cols * width
  }
  assert.equal(field("input_bytes"), size)
  const output = shape("output")
  const length = field("output_bytes")
  assert.equal(length, output[0] * output[1] * width)
  const offset = field("output_offset")
  const scratch = (offset - size) / width
  assert.ok(Number.isInteger(scratch) && scratch >= 0 && scratch <= 2 ** 26,
            "invalid workspace")
  if (layout !== undefined) {
    assert.equal(width, layout.element_bytes)
    assert.deepEqual(inputs, layout.inputs, "input shape mismatch")
    assert.deepEqual(output, layout.output, "output shape mismatch")
    if (layout.scratch_words !== undefined) assert.equal(scratch, layout.scratch_words)
  }
  assert.deepEqual(Object.keys(api).sort(), names.sort(), "unexpected exports")
  assert.ok(api.memory instanceof WebAssembly.Memory)
  assert.ok(api.memory.buffer instanceof ArrayBuffer, "shared memory")
  const end = offset + length
  assert.ok(end <= 2 ** 32, "address overflow")
  assert.equal(api.memory.buffer.byteLength, Math.ceil(end / 65536) * 65536)
  assert.throws(() => api.memory.grow(1), RangeError, "memory must have a fixed limit")
  const mem = Buffer.from(api.memory.buffer)

  // Trapping before the first store protects even an old result and any
  // scratch data. Check every byte of memory after every incorrect claim.
  function reject() {
    const snapshot = Buffer.from(mem)
    for (const bad of [0, size - 1, size + 1, 0xffffffff]) {
      assert.throws(() => api.run(bad), WebAssembly.RuntimeError, "accepted length " + bad)
      assert.ok(mem.equals(snapshot), "wrong length changed memory")
    }
  }

  function execute(fn, input, fill) {
    mem.fill(fill)
    input.copy(mem)
    const actual = fn(input.length)
    assert.ok(Number.isInteger(actual) && (actual >>> 0) === offset, "wrong output address")
    assert.ok(mem.subarray(0, size).equals(input), "modified tensor input")
    assert.ok(mem.subarray(end).every(b => b === fill), "write past result")
    const result = Buffer.from(mem.subarray(offset, end))
    for (let p = 0; p < result.length; p += width) {
      if (width === 4 && Number.isNaN(result.readFloatLE(p))) {
        assert.equal(result.readUInt32LE(p), 0x7fc00000)
      } else if (width === 8 && Number.isNaN(result.readDoubleLE(p))) {
        assert.equal(result.readBigUInt64LE(p), 0x7ff8000000000000n)
      }
    }
    return result
  }

  const input = readFileSync(0)
  assert.equal(input.length, size, "wrong number of input bytes")
  const answer = execute(api.run, input, 0xa5)
  reject()
  // All currently supported operations map all-positive-zero inputs to
  // positive zeros. Reuse the same instance with different data.
  const zero = execute(api[name], Buffer.alloc(size), 0xff)
  assert.ok(zero.every(b => b === 0), "stale data on a zero input")
  const repeated = execute(api[name], input, 0x5a)
  assert.ok(repeated.equals(answer), "inconsistent result on reuse")
  return answer
}

const [file, entry, metadata, ...extra] = process.argv.slice(2)
assert.ok(file && !extra.length, "expected module.wasm [entry] [layout.json]")
const layout = metadata === undefined ? undefined : JSON.parse(readFileSync(metadata, "utf8"))
process.stdout.write(checkModule(readFileSync(file), entry, layout))
