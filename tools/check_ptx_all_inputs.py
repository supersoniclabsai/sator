"""Verify portable PTX and Wasm, with synthetic substitutions of each input."""
from pathlib import Path
import subprocess
import sys
import tempfile

from verify import ROOT, verifier


def main(tmp, tenet):
    def run(*args):
        subprocess.run(args, cwd=tmp, check=True, timeout=600)

    host = ROOT / "tools/opera.mjs"
    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    run(sys.executable, ROOT / "tools/assemble_opera.py", "--portable", "-o", "full.sator")
    run("node", host, "seed.wasm", "full.sator", "-o", "full.wasm")
    arithmetic = ROOT / "examples/arithmetic64/main.sator"
    extrema = ROOT / "examples/extrema64/main.sator"

    def compile_pair(src, entry, label):
        pair = (tmp / (label + ".wasm"), tmp / (label + ".ptx"))
        for path, flags in zip(pair, [[], ["--ptx"]]):
            run("node", host, "full.wasm", src, "--portable", "--binary64", *flags,
                "--entry", entry, "-o", path)
        return pair

    with verifier(binary64=True) as verify:
        def review(src, entry, wasm, ptx, reject=False):
            p = verify(None, entry, [src], [], wasm=wasm, ptx=ptx, all_inputs=True)
            if reject:
                if not p.returncode or "mismatched Wasm or PTX artifact" not in p.stdout or "TENET_ACCEPT" in p.stdout:
                    raise SystemExit(f"unexpected universal PTX verdict {p}")
                print("synthetic rejection", src.name, entry, wasm.name, ptx.name, p.returncode, flush=True)
            elif p.returncode or p.stdout != "TENET_ACCEPT binary64-all-inputs-ptx 0\n":
                raise SystemExit(f"expected universal PTX verdict {p}")
            else:
                print("all input pairs and lanes", src.parent.name, entry, flush=True)

        for src, entries in [(arithmetic, ("main", "difference", "product", "quotient")),
                             (extrema, ("main", "greater"))]:
            for entry in entries:
                review(src, entry, *compile_pair(src, entry, src.parent.name + "-" + entry))

        wasm = tmp / "arithmetic64-main.wasm"
        ptx = tmp / "arithmetic64-main.ptx"
        changed = tmp / "wrong.sator"
        changed.write_text(arithmetic.read_text().replace("return x + y", "return x - y"))
        other_wasm, other_ptx = compile_pair(changed, "main", "wrong")
        review(changed, "main", other_wasm, other_ptx)
        review(arithmetic, "main", other_wasm, other_ptx, True)
        review(arithmetic, "main", other_wasm, ptx, True)
        review(arithmetic, "main", wasm, other_ptx, True)
        for name, before, after in [
            ("operation", b"add.rn.f64", b"sub.rn.f64"),
            ("lane", b"setp.ge.u64", b"setp.gt.u64"),
            ("stride", b"%n, 8, %base", b"%n, 0, %base"),
            ("other-method", b"div.rn.f64", b"mul.rn.f64"),
        ]:
            original = ptx.read_bytes()
            if original.count(before) != 1:
                raise SystemExit(f"expected one PTX mutation site for {name}")
            bad = tmp / (name + ".ptx")
            bad.write_bytes(original.replace(before, after))
            review(arithmetic, "main", wasm, bad, True)
        reverse = tmp / "reverse.sator"
        reverse.write_text(arithmetic.read_text().replace("return x + y", "return y + x"))
        review(reverse, "main", *compile_pair(reverse, "main", "reverse"), reject=True)

    run(tenet, "verify", extrema, "--entry", "greater", "--binary64", "--all-inputs",
        "--wasm", "extrema64-greater.wasm", "--ptx", "extrema64-greater.ptx", "--unified-wasm", "full.wasm")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="tenet-ptx-pairs-") as directory:
        main(Path(directory), Path(sys.argv[1]).resolve(strict=True))
