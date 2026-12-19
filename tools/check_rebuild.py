"""Compare every rebuilt OPERA stage with Node and inject a synthetic stage defect."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from verify import ROOT


def main(opera, tmp, family):
    if family not in ("scalar", "binary64"):
        raise SystemExit("expected scalar or binary64")
    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not lean:
        raise SystemExit("expected Lean")
    empty = tmp / "empty"
    empty.mkdir()
    env = dict(os.environ, PATH=str(empty), SATOR_LEAN=lean, SATOR_RUSTC=str(empty / "rustc"))
    driver = ROOT / "tools/opera.mjs"
    seed = tmp / "seed.wasm"

    def run(*cmd):
        subprocess.run(cmd, cwd=tmp, check=True, timeout=180)

    run(opera, "bootstrap", "-o", seed)
    fp = family == "binary64"
    src = ROOT / ("examples/checked64/tree.sator" if fp else "examples/linked/main.sator")
    common = [src, "--contract", src.with_name("spec.sator")]
    if fp:
        common.extend(["--binary64", "--arg", "257", "--arg", "1.0000000000000002", "--result", "33153"])

    def compile_one(root, compiler, options, out, error=None):
        cmd = [sys.executable, root / "tools/compile_sator.py", *common,
               "--compiler-wasm", compiler, *options, "-o", out]
        result = subprocess.run(cmd, cwd=tmp, env=env, text=True, capture_output=True, timeout=720)
        if error:
            if not result.returncode or error not in result.stderr or "TENET_ACCEPT" in result.stdout or out.exists():
                raise SystemExit(f"unexpected publication or rejection {result}")
            print("synthetic rejection", result.returncode, result.stderr.strip(), "output absent", flush=True)
            return
        kind = ("direct-binary64-" if fp else "direct-") + out.name
        if result.returncode or not result.stdout.startswith(
                "Lean replay reproduced the compiler and all selected OPERA stages\n"
                f"TENET_ACCEPT {kind} 1\n"):
            raise SystemExit(str(result))
        print(result.stdout.strip(), flush=True)

    for target in ("wasm", "elf", "ptx", "verilog"):
        opts = [] if target == "wasm" else ["--" + target]
        artifact = tmp / target
        compile_one(ROOT, seed, opts, artifact)
        flags = ["--binary64"] if fp else ([] if opts else ["--linked"])
        reference = tmp / ("node-" + target)
        run("node", driver, seed, src, *flags, *opts, "-o", reference)
        if artifact.read_bytes() != reference.read_bytes():
            raise SystemExit(f"{family} {target} differs from the standalone Wasm compiler")
        print(f"{family} {target} identical in Lean and Node", flush=True)

    if fp:
        bad = tmp / "bad.wasm"
        bad.write_bytes(seed.read_bytes() + b"\0")
        compile_one(ROOT, bad, [], tmp / "bad-result", "compiler replay failed")
        return

    # Synthetic compiler accepts its own source unchanged and corrupts
    # only a request of the scalar Wasm writer's size. The original
    # pipeline would produce the right final answer from the stage sources.
    for folder in ("tools", "opera", "proof", "verifier"):
        (tmp / folder).mkdir()
    for name in ("lean-toolchain", "tools/compile_sator.py", "tools/verify.py",
                 "verifier/CompileMain.lean", "opera/scalar.sator", "opera/wasm.sator"):
        shutil.copyfile(ROOT / name, tmp / name)
    for path in (ROOT / "proof").glob("*.lean"):
        shutil.copyfile(path, tmp / "proof" / path.name)
    source = (ROOT / "opera/compiler.sator").read_text()
    first, marker, last = source.rpartition("  return result\n")
    if not marker:
        raise SystemExit("missing compiler return")
    n = (tmp / "opera/wasm.sator").stat().st_size + 1 + len("compile")
    broken = tmp / "opera/compiler.sator"
    broken.write_text(first + f"  if len(input) == {n}\n    result[0] = 1\n  end\n" + marker + last)
    mutant = tmp / "mutant.wasm"
    again = tmp / "again.wasm"
    run("node", driver, seed, broken, "-o", mutant)
    run("node", driver, mutant, broken, "-o", again)
    if mutant.read_bytes() != again.read_bytes():
        raise SystemExit("synthetic compiler did not reproduce itself")
    compile_one(tmp, mutant, [], tmp / "wrong", "OPERA compile: rebuilt OPERA stage differs from source")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="opera-rebuild-") as d:
        main(Path(sys.argv[1]).resolve(strict=True), Path(d), sys.argv[2])
