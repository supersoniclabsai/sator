"""Exercise portable scalar laws and binary64 observations with synthetic substitutions."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from verify import ROOT, verifier


def main(tmp, tenet, family):
    if family not in ("scalar", "binary64"):
        raise SystemExit("expected scalar or binary64")
    fp = family == "binary64"
    src = ROOT / ("examples/checked64/tree.sator" if fp else "examples/linked/main.sator")
    law = src.with_name("spec.sator")
    seed = tmp / "seed.wasm"
    compiler = tmp / "portable.wasm"
    host = ROOT / "tools/opera.mjs"

    def run(*args):
        subprocess.run(args, cwd=tmp, check=True, timeout=300)

    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", seed)
    run(sys.executable, ROOT / "tools/assemble_opera.py", "--portable", "-o", "portable.sator")
    run("node", host, seed, "portable.sator", "-o", compiler)
    files = []
    for target in ("wasm", "elf", "ptx", "verilog"):
        path = tmp / ("app." + target)
        flags = ["--binary64"] if fp else []
        if target != "wasm":
            flags.append("--" + target)
        elif not fp:
            flags.append("--linked")
        run("node", host, compiler, src, "--portable", *flags, "-o", path)
        files.append(path)

    args = ["257", "1.0000000000000002"]
    observation = ("33153", args) if fp else None
    failure = "invalid binary64 invocation" if fp else "unsupported scalar source"
    bad_law = tmp / "synthetic-law.sator"
    bad_law.write_text(law.read_text().replace(" == ", " != "))
    wrong = tmp / "synthetic-source.sator"
    before, after = ("double(lo) + correction", "double(lo) - correction") if fp else ("add(b, y)", "add(b, x)")
    wrong.write_text(src.read_text().replace(before, after))
    with verifier(portable=fp, portable_scalar=not fp) as review:
        def check(label, *, source=src, spec=law, seed_file=compiler, images=files, obs=observation, error=None):
            p = review(source, "main", seed_file, *images, contracts=[spec], observation=obs)
            if error is None:
                if p.returncode or p.stdout != f"TENET_ACCEPT portable-{family} 1\n":
                    raise SystemExit(f"unexpected portable acceptance result {p}")
                print(p.stdout, end="", flush=True)
            elif not p.returncode or error not in p.stdout or "TENET_ACCEPT" in p.stdout:
                raise SystemExit(f"unexpected {label} result {p}")
            else:
                print("synthetic rejection", label, p.returncode, p.stdout.splitlines()[0], flush=True)

        check("original")
        check("source", source=wrong, error=failure)
        check("compiler", seed_file=seed, error=failure)
        for i, path in enumerate(files):
            corrupted = tmp / ("synthetic-" + path.name)
            data = bytearray(path.read_bytes())
            data[-1] ^= 1
            corrupted.write_bytes(data)
            check(path.name, images=[*files[:i], corrupted, *files[i+1:]], error=failure)
        check("false contract", spec=bad_law, error=failure if fp else "kernel replay failed")
        if fp:
            check("result", obs=("33154", args), error=failure)
            check("arguments", obs=("33153", ["257", "1"]), error=failure)

    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not lean:
        raise SystemExit("expected Lean")
    empty = tmp / "no-tools"
    empty.mkdir()
    env = dict(os.environ, PATH=str(empty), SATOR_LEAN=lean, SATOR_RUSTC=str(empty / "rustc"))
    cmd = [tenet, "verify", src, "--contract", law, "--unified-wasm", compiler, "--wasm", files[0],
           "--all-targets", *files[1:]]
    if fp:
        cmd.extend(["--binary64", "--result", "33153", "--", *args])
    p = subprocess.run(cmd, cwd=tmp, env=env, text=True, capture_output=True, timeout=1200)
    expected = "checked binary64 main for this invocation (1 contract," if fp else "verified scalar main (1 law,"
    if p.returncode or not p.stdout.startswith(expected) or "portable OPERA" not in p.stdout:
        raise SystemExit(f"unexpected isolated verdict {p}")
    print(p.stdout, end="", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="portable-contracts-") as folder:
        main(Path(folder), Path(sys.argv[1]).resolve(strict=True), sys.argv[2])
