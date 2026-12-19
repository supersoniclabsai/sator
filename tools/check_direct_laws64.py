"""Check exact F64 laws against direct artifacts and synthetic bit patterns."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from check_all_inputs import NODE
from check_soft64 import SIGN, NAN, INF, bits
from verify import ROOT, verifier


def check(tmp, tenet):
    def run(*args):
        subprocess.run(args, cwd=tmp, check=True, timeout=600)

    def fixture(label, text):
        path = tmp / (label + ".sator")
        path.write_text(text)
        return path

    host = ROOT / "tools/opera.mjs"
    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    run(sys.executable, ROOT / "tools/assemble_opera.py", "--portable", "-o", "full.sator")
    run("node", host, "seed.wasm", "full.sator", "-o", "full.wasm")

    def emit(src, label, target):
        path = tmp / (label + "." + target)
        flags = [] if target == "wasm" else ["--" + target]
        run("node", host, "full.wasm", src, "--portable", "--binary64", *flags, "-o", path)
        return path

    with verifier(binary64=True) as verify:
        def inspect(src, spec, wasm, kind, image, valid):
            device = {} if kind == "wasm" else {kind: image}
            p = verify(None, "main", [src], [spec], wasm=wasm, all_inputs=True, **device)
            suffix = "" if kind == "wasm" else "-" + kind
            if valid:
                if p.returncode or p.stdout != f"TENET_ACCEPT binary64-all-inputs{suffix} 1\n":
                    raise SystemExit(f"missing direct law verdict: {p}")
            elif not p.returncode or "TENET_ACCEPT" in p.stdout or "--all-inputs requires matching" not in p.stdout:
                raise SystemExit(f"unexpected direct law verdict: {p}")
            print("synthetic", kind, src.name, spec.name, image.name, p.returncode, flush=True)

        for name, expr, wrong, a, b, value in [
            ("min", "min(x, y)", "max(x, y)", SIGN, 0, SIGN),
            ("max", "max(x, y)", "min(x, y)", INF + 1, bits(1.0), bits(1.0)),
            ("nan", "x / y", "y / x", 0, 0, NAN),
            ("signed", "y - x", "x - y", 0, SIGN, SIGN),
            ("literal", "-0.0f64", "0.0f64", 0, 0, SIGN),
            ("tree", "(x + y) * (x - y)", "(x + y) * (y - x)", bits(3.0), bits(2.0), bits(5.0)),
        ]:
            program = f"kernel def main(x: F64, y: F64): F64\n  return {expr}\nend\n"
            law = f"""law exact(x: F64, y: F64)
  want = {expr}
  got = main(x, y)
  bits_lo(got) == bits_lo(want) && bits_hi(got) == bits_hi(want)
end
"""
            src = fixture(name, program)
            spec = fixture(name + "_spec", law)
            bad = fixture(name + "_bad", law.replace(expr, wrong))
            wasm = emit(src, name, "wasm")
            data = subprocess.check_output(["node", "-e", NODE, wasm, "main"],
                                           input=struct.pack("<QQ", a, b), timeout=60)
            if data != struct.pack("<Q", value):
                raise SystemExit(f"wrong synthetic {name} bits: {data.hex()}")
            print("synthetic Node result", name, hex(value), flush=True)
            inspect(src, spec, wasm, "wasm", wasm, True)
            inspect(src, bad, wasm, "wasm", wasm, False)
            if name == "tree":
                other = fixture("alternate", program.replace(expr, wrong))
                for kind in ("elf", "ptx", "verilog"):
                    image = emit(src, name, kind)
                    inspect(src, spec, wasm, kind, image, True)
                    inspect(src, bad, wasm, kind, image, False)
                    inspect(src, spec, wasm, kind, emit(other, "alternate", kind), False)

    run(tenet, "verify", src, "--binary64", "--all-inputs", "--contract", spec,
        "--wasm", wasm, "--ptx", tmp / "tree.ptx")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="direct-laws64-") as folder:
        check(Path(folder), Path(sys.argv[1]).resolve(strict=True))
