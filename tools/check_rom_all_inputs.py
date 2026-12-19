"""Universal F64 ROM verdicts and Icarus simulation on synthetic programs and inputs."""
from pathlib import Path
import subprocess
import sys
import tempfile

from check_rtl64 import simulate
from check_soft64 import OPS, cases, oracle
from verify import ROOT, hardware, verifier


def main(tmp, tenet):
    def run(*args):
        subprocess.run(args, cwd=tmp, check=True, timeout=600)

    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    run(sys.executable, ROOT / "tools/assemble_opera.py", "--portable", "-o", "full.sator")
    host = ROOT / "tools/opera.mjs"
    run("node", host, "seed.wasm", "full.sator", "-o", "full.wasm")
    inputs = [([x, y], oracle(x, y, literal)) for x, y, literal in cases()]
    images = {}
    with verifier(binary64=True) as verify:
        def review(source, wasm, rtl, reject=False):
            result = verify(None, "main", [source], [], wasm=wasm, verilog=rtl, all_inputs=True)
            if reject:
                if (not result.returncode or "mismatched Wasm or Verilog artifact" not in result.stdout
                        or "TENET_ACCEPT" in result.stdout):
                    raise SystemExit(f"unexpected ROM verdict {result}")
                print("synthetic rejection", source.name, wasm.name, rtl.name, result.returncode, flush=True)
            elif result.returncode or result.stdout != "TENET_ACCEPT binary64-all-inputs-verilog 0\n":
                raise SystemExit(f"missing universal ROM verdict {result}")
            else:
                print("synthetic ROM accepted for all input pairs", source.name, flush=True)

        for op, expr in zip(("add", "sub", "mul", "div", "min", "max"),
                            ("x + y", "x - y", "x * y", "x / y", "min(x, y)", "max(x, y)")):
            src, wasm, rtl = [tmp / (op + suffix) for suffix in (".sator", ".wasm", ".v")]
            # Check a nonzero entry index and absolute ROM targets.
            src.write_text("kernel def extra(x: F64): F64\n  return x\nend\n\n"
                           f"kernel def main(x: F64, y: F64): F64\n  return {expr}\nend\n")
            for out, flags in ((wasm, []), (rtl, ["--verilog"])):
                run("node", host, "full.wasm", src, "--portable", "--binary64", *flags, "-o", out)
            review(src, wasm, rtl)
            simulate(tmp, rtl, [(pair, values[OPS.index(op)]) for pair, values in inputs])
            images[op] = src, wasm, rtl

        src, wasm, rtl = images["add"]
        _, other, other_rtl = images["sub"]
        review(src, other, other_rtl, True)
        review(src, wasm, other_rtl, True)
        review(src, other, rtl, True)
        raw = rtl.read_bytes()
        if not raw.endswith(hardware()):
            raise SystemExit("missing trusted hardware")
        for name, old, new in [("entry", b".ENTRY(1)", b".ENTRY(0)"),
                               ("opcode", b"ins=72'ha00000000000000000", b"ins=72'ha10000000000000000")]:
            if raw.count(old) != 1:
                raise SystemExit(f"expected one ROM mutation site for {name}")
            changed = tmp / (name + ".v")
            changed.write_bytes(raw.replace(old, new))
            review(src, wasm, changed, True)
        changed = tmp / "library.v"
        changed.write_bytes(raw[:-1] + bytes([raw[-1] ^ 1]))
        review(src, wasm, changed, True)

    run(tenet, "verify", "min.sator", "--binary64", "--all-inputs", "--wasm", "min.wasm",
        "--verilog", "min.v", "--unified-wasm", "full.wasm")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="tenet-rom-pairs-") as folder:
        main(Path(folder), Path(sys.argv[1]).resolve(strict=True))
