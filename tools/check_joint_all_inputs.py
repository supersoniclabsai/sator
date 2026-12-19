"""Check all four portable outputs in one verdict and mix synthetic substitutions."""
from pathlib import Path
import subprocess
import sys
import tempfile

from verify import ROOT, verifier


def main(tmp, tenet):
    def run(*args):
        subprocess.run(args, cwd=tmp, check=True, timeout=900)

    host = ROOT / "tools/opera.mjs"
    seed = tmp / "seed.wasm"
    full = tmp / "full.wasm"
    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", seed)
    run(sys.executable, ROOT / "tools/assemble_opera.py", "--portable", "-o", "full.sator")
    run("node", host, seed, "full.sator", "-o", full)
    src = ROOT / "examples/arithmetic64/main.sator"
    changed = tmp / "synthetic.sator"
    changed.write_text(src.read_text().replace("return x + y", "return x - y"))

    def compile_set(source, name):
        outputs = []
        for suffix, flags in (("wasm", []), ("elf", ["--elf"]), ("ptx", ["--ptx"]), ("v", ["--verilog"])):
            path = tmp / (name + "." + suffix)
            run("node", host, full, source, "--portable", "--binary64", *flags, "-o", path)
            outputs.append(path)
        return [source, "main", full, *outputs]

    original = compile_set(src, "original")
    other = compile_set(changed, "synthetic")
    with verifier(portable=True) as review:
        def reject(label, files):
            p = review(*files)
            if (not p.returncode or "mismatched portable compiler, trace or artifact" not in p.stdout
                    or "TENET_ACCEPT" in p.stdout):
                raise SystemExit(f"unexpected portable verdict {p}")
            print("synthetic rejection", label, p.returncode, flush=True)

        # All four files are valid for subtraction. They must fail as a set for addition.
        p = review(*other)
        if p.returncode or p.stdout != "TENET_ACCEPT portable-binary64-all-inputs 0\n":
            raise SystemExit(f"expected a joint verdict for synthetic subtraction {p}")
        print("synthetic subtraction", p.stdout, end="", flush=True)
        reject("valid outputs for wrong source", [src, *other[1:]])
        for i, label in enumerate(("source", "entry", "compiler", "wasm", "elf", "ptx", "verilog")):
            files = original.copy()
            files[i] = {1: "difference", 2: seed}.get(i, other[i])
            reject(label, files)
        bad = tmp / "synthetic-library.v"
        bad.write_bytes(original[-1].read_bytes() + b"\n")
        reject("library", [*original[:-1], bad])
    args = [src, "--binary64", "--all-inputs", "--unified-wasm", full,
            "--wasm", original[3], "--all-targets", *original[4:]]
    for extra in (["--contract", changed], ["--ptx", other[5]], ["--result", "0"]):
        p = subprocess.run([tenet, "verify", *args, *extra], cwd=tmp, text=True, capture_output=True, timeout=60)
        if not p.returncode or "--all-" not in p.stderr or "verified" in p.stdout:
            raise SystemExit(f"unexpected option verdict {p}")
        print("synthetic incompatible option", extra[0], p.returncode, flush=True)
    run(tenet, "verify", *args)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="tenet-joint-") as folder:
        main(Path(folder), Path(sys.argv[1]).resolve(strict=True))
