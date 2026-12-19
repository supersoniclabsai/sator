"""Compare CPU, Node and independent Lean observations on trusted test programs."""
from pathlib import Path
import subprocess
import sys
import tempfile

from verify import ROOT, verifier


NODE = """
const [path,name,type,...args] = process.argv.slice(1);
const m = new WebAssembly.Module(require('fs').readFileSync(path));
if (WebAssembly.Module.imports(m).length || WebAssembly.Module.exports(m).length !== 1)
  throw new Error("unexpected kernel ABI");
const f = new WebAssembly.Instance(m).exports[name];
try {
  const v = f(...args.map(Number));
  console.log(type === 'word' ? (v >>> 0) : Object.is(v, -0) ? '-0' : String(v));
} catch (e) {
  if (!(e instanceof WebAssembly.RuntimeError)) throw e;
  console.log("trap");
}
"""

# Synthetic inputs exercise both branches, locals with the same name,
# lazy operands, scratch reuse, NaN and signed-zero choices.
LOGIC = """kernel def main(x: F64, b: Bool, z: U32): Bool
  nan = as_double(123, 0x7ff00000)
  tiny = as_double(1, 0)
  if b
    k = bits_hi(min(-0.0f64, 0.0f64))
    hi = bits_hi(max(nan, min(x, nan)))
    return k == 0x80000000 && hi == bits_hi(x) && bits_lo(tiny + tiny) == 2
  else
    k = sqrt(abs(-x))
    ok = select(b, 1 / z, max(min(7, 6), 5)) == 6
    return ok && k == 3.0f64 && word(nan) == 0 && bits_hi(nan) == 0x7ff80000 && (!b || 1 / z == 1)
  end
end
"""


def run(*args):
    return subprocess.check_output(args, text=True).strip()


def test(tenet, tmp, verify):
    runner = tenet.with_name("sator" + tenet.suffix)

    def fixture(name, text):
        path = tmp / (name + ".sator")
        path.write_text(text, encoding="utf8")
        return path

    def compile_pair(src, entry="main", law=None):
        name = tmp / src.stem
        wasm = name.with_suffix(".wasm")
        native = name.with_suffix(".bin")
        run(runner, "build", src, "--entry", entry, "--target", "wasm", "-o", wasm)
        run(runner, "build", src, "--entry", entry, "-o", native)
        specs = ["--contract", law] if law else []
        run(tenet, "evidence", src, "--entry", entry, "--binary64", *specs, "-o", name)

        def check(inputs, expected, ty="double"):
            result = run("node", "-e", NODE, wasm, entry, ty, *inputs)
            if result != expected:
                raise SystemExit(f"{src.name} {inputs}: Node {result}, expected {expected}")
            if expected == "trap":
                print(src.name, inputs, "Wasm trap", flush=True)
                return
            actual = run(native, *inputs)
            if actual != expected:
                raise SystemExit(f"{src.name} {inputs}: CPU {actual}, expected {expected}")
            verdict = verify(name, entry, [src], [law] if law else [], (result, inputs), wasm=wasm)
            if verdict.returncode or verdict.stdout != f"TENET_ACCEPT binary64-wasm {int(law is not None)}\n":
                raise SystemExit(f"{src.name} {inputs}: {verdict.stdout}")
            print(src.name, inputs, "CPU and Wasm", result, verdict.stdout.strip(), flush=True)

        return wasm, name, check

    tree = ROOT / "examples/checked64/tree.sator"
    law = tree.with_name("spec.sator")
    image, bundle, check = compile_pair(tree, law=law)
    args = ["257", "1.0000000000000002"]
    check(args, "33153")
    check(["0", "1"], "0")
    cli = run(tenet, "verify", tree, "--binary64", "--contract", law, "--evidence", bundle,
              "--wasm", image, "--result", "33153", "--", *args)
    if "Rust source, Wasm bytes" not in cli:
        raise SystemExit(cli)
    print(cli, flush=True)

    def reject(label, source, directory, bad, observation, contracts):
        r = verify(directory, "main", [source], contracts, observation, wasm=bad)
        if not r.returncode or "Wasm artifact mismatch" not in r.stdout or "TENET_ACCEPT" in r.stdout:
            raise SystemExit(f"{label}: unexpected verdict {r.stdout}")
        print("synthetic", label, r.stdout.strip(), flush=True)

    damaged = tmp / "damaged.wasm"
    for i in [0, len(image.read_bytes()) // 2, -1]:
        data = bytearray(image.read_bytes())
        data[i] ^= 1
        damaged.write_bytes(data)
        reject(f"flip byte {i}", tree, bundle, damaged, ("33153", args), [law])

    print("synthetic programs", flush=True)
    _, _, logic = compile_pair(fixture("logic", LOGIC))
    for b in ["0", "1"]:
        logic(["9", b, "0"], "1")
    logic(["9", "2", "0"], "trap")
    signed = fixture("signed", """kernel def first(a: F64): F64
  return a
end
kernel def choose(a: F64, b: F64): F64
  return first(max(a, b))
end
""")
    _, _, choose = compile_pair(signed, "choose")
    choose(["-0", "0"], "-0")
    choose(["0", "-0"], "0")
    choose(["NaN", "NaN"], "NaN")
    word = fixture("word", "kernel def main(x: F64): U32\n  return word(x)\nend\n")
    _, _, saturate = compile_pair(word)
    saturate(["4294967296"], "4294967295", "word")
    saturate(["-1"], "0", "word")
    plus = fixture("plus", "kernel def main(x: F64): F64\n  return x + 1.0f64\nend\n")
    times = fixture("times", "kernel def main(x: F64): F64\n  return x * 2.0f64\nend\n")
    _, data, add = compile_pair(plus)
    other, _, mul = compile_pair(times)
    add(["1"], "2")
    mul(["1"], "2")
    reject("valid Wasm for wrong source with identical observation", plus, data, other, ("2", ["1"]), [])
    rem = fixture("rem", "kernel def main(x: F64): F64\n  return x % 2.0f64\nend\n")
    out = tmp / "unsupported.wasm"
    cmd = subprocess.run([runner, "build", rem, "--target", "wasm", "-o", out],
                         capture_output=True, text=True)
    if cmd.returncode == 0 or out.exists() or "F64 remainder" not in cmd.stderr:
        raise SystemExit(f"unsupported Wasm remainder: {cmd}")
    print("synthetic unsupported remainder rejected before publication")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="sator-wasm-") as tmp, verifier(binary64=True) as verify:
        test(Path(sys.argv[1]).resolve(strict=True), Path(tmp), verify)
