"""Check universal F64 translation, including synthetic negative cases and Node execution."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from check_soft64 import cases, oracle
from verify import ROOT, verifier


# Keep all input and result bits on the wire, including signed zero.
NODE = """
const fs = require("node:fs");
const args = fs.readFileSync(0);
const image = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
const fn = new WebAssembly.Instance(image).exports[process.argv[2]];
const out = Buffer.alloc(args.length / 2);
for (let i=0; i<args.length; i+=16)
  out.writeDoubleLE(fn(args.readDoubleLE(i), args.readDoubleLE(i+8)), i/2);
process.stdout.write(out);
"""


def main(tmp, tenet):
    def run(*cmd):
        subprocess.run(cmd, check=True, cwd=tmp, timeout=180)

    src = ROOT / "examples/arithmetic64/main.sator"
    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    run(sys.executable, ROOT / "tools/assemble_opera.py", "--portable", "-o", "full.sator")
    host = ROOT / "tools/opera.mjs"
    run("node", host, "seed.wasm", "full.sator", "-o", "full.wasm")

    def compile_entry(source, name, out):
        run("node", host, "full.wasm", source, "--portable", "--binary64", "--entry", name, "-o", out)
        return tmp / out

    rows = list(cases())
    payload = b"".join(struct.pack("<QQ", a, b) for a, b, _ in rows)
    expected = [oracle(*row)[:4] for row in rows]
    with verifier(binary64=True) as check:
        def review(source, entry, wasm, reject=False):
            result = check(None, entry, [source], [], wasm=wasm, all_inputs=True)
            if reject:
                if (not result.returncode or "expected a matching F64 Wasm entry" not in result.stdout
                        or "TENET_ACCEPT" in result.stdout):
                    raise SystemExit(f"unexpected universal verdict {result}")
                print("synthetic rejection", wasm.name, result.returncode, flush=True)
            elif result.returncode or result.stdout != "TENET_ACCEPT binary64-all-inputs 0\n":
                raise SystemExit(f"missing universal verdict {result}")

        for i, name in enumerate(("main", "difference", "product", "quotient")):
            wasm = compile_entry(src, name, name + ".wasm")
            review(src, name, wasm)
            data = subprocess.check_output(["node", "-e", NODE, wasm, name], input=payload, timeout=60)
            want = b"".join(struct.pack("<Q", row[i]) for row in expected)
            if data != want:
                raise SystemExit(f"unexpected F64 execution for {name}")
            print(name, "Lean all-input translation and", len(rows), "synthetic Node pairs passed", flush=True)

        review(src, "main", tmp / "difference.wasm", True)
        reverse = tmp / "reverse.sator"
        reverse.write_text("kernel def main(x: F64, y: F64): F64\n  return y - x\nend\n")
        backwards = compile_entry(reverse, "main", "reverse.wasm")
        review(reverse, "main", backwards, True)
        review(src, "main", backwards, True)
        changed = tmp / "changed.wasm"
        raw = (tmp / "main.wasm").read_bytes()
        pos = raw.index(bytes.fromhex("20002001a02102")) + 4
        changed.write_bytes(raw[:pos] + b"\\xa1" + raw[pos+1:])
        review(src, "main", changed, True)
        # Also replace the add opcode with sub without changing the module
        # length. Require the resulting file to be executable WebAssembly.
        swapped = tmp / "swapped.wasm"
        swapped.write_bytes(raw[:pos] + bytes([0xa1]) + raw[pos+1:])
        result = subprocess.check_output(["node", "-e", NODE, swapped, "main"],
                                         input=struct.pack("<dd", 5.0, 2.0), timeout=60)
        if result != struct.pack("<d", 3.0):
            raise SystemExit("synthetic subtraction did not execute")
        review(src, "main", swapped, True)

    cmd = [tenet, "verify", src, "--binary64", "--all-inputs", "--wasm", "main.wasm"]
    for extra in (["--result", "0"], ["--contract", ROOT / "examples/checked64/spec.sator"]):
        p = subprocess.run([*cmd, *extra], cwd=tmp, text=True, capture_output=True, timeout=60)
        if not p.returncode or "--all-inputs requires" not in p.stderr:
            raise SystemExit(f"unexpected mixed mode {p}")
        print("synthetic incompatible option", extra[0], p.returncode, flush=True)
    run(*cmd, "--unified-wasm", "full.wasm")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="tenet-arithmetic-") as directory:
        main(Path(directory), Path(sys.argv[1]).resolve(strict=True))
