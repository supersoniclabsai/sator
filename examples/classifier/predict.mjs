// Load the compiled network in Node. In a browser use fetch for the bytes.
// The five inputs are observations, hidden weights, hidden bias,
// output weights and output bias, in the order in main.sator.
import { readFile } from "node:fs/promises"

const bytes = await readFile(new URL("./build/classifier.wasm", import.meta.url))
const { instance } = await WebAssembly.instantiate(bytes)
const { memory, run, input_bytes, output_bytes } = instance.exports
const input = [
  2, -1, -1, 2,
  1, 0, -1, 0, 1, 0, 1, 0, -1, 1,
  0, 0, 0, 0, -0.5,
  1, 0, 0, 1, 0, 1, 1, 0, 1, 1,
  0.25, -0.25
]

const view = new DataView(memory.buffer)
if (input.length * 4 !== input_bytes.value) throw new Error("Wrong input shape")
input.forEach((x, i) => view.setFloat32(4 * i, x, true))
const offset = run(input.length * 4) >>> 0
for (let i = 0; i < output_bytes.value; i += 8) {
  const a = view.getFloat32(offset + i, true)
  const b = view.getFloat32(offset + i + 4, true)
  console.log(`${a},${b}`)
}
