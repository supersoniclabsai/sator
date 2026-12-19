"""Compile in an isolated source-only tree, then cross-check with Node."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from verify import ROOT


def main(opera, tmp):
    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    node = shutil.which("node")
    if not lean or not node:
        raise SystemExit("expected Lean and Node")
    empty = tmp / "empty"
    empty.mkdir()
    env = dict(os.environ, PATH=str(empty), SATOR_LEAN=lean,
               PYTHONDONTWRITEBYTECODE="1", SATOR_RUSTC=str(empty / "rustc"))
    for name in ["lean-toolchain", "tools/verify.py", "tools/compile_sator.py",
                 "verifier/CompileMain.lean", "verifier/Main.lean", "verifier/FloatMain.lean",
                 "opera/compiler.sator", "opera/float.sator", "opera/scalar.sator", "opera/wasm.sator",
                 "examples/linked/main.sator", "examples/linked/spec.sator",
                 "examples/checked64/tree.sator", "examples/checked64/spec.sator"]:
        (tmp / name).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT / name, tmp / name)
    (tmp / "proof").mkdir()
    for path in (ROOT / "proof").glob("*.lean"):
        shutil.copyfile(path, tmp / "proof" / path.name)

    def compile_one(source, out, *opts, error=None):
        cmd = [sys.executable, "tools/compile_sator.py", source, "-o", out, *opts]
        r = subprocess.run(cmd, cwd=tmp, env=env, capture_output=True, text=True, timeout=450)
        if error:
            if not r.returncode or error not in r.stderr or (tmp / out).exists():
                raise SystemExit(r.stderr or r.stdout or "unexpected publication")
            print("synthetic rejection", r.returncode, r.stderr.strip(), "output absent", flush=True)
            return
        kind = "direct-binary64-wasm" if "--binary64" in opts else "direct-wasm"
        if r.returncode or not r.stdout.startswith(f"TENET_ACCEPT {kind} 1\n") or not (tmp / out).is_file():
            raise SystemExit(r.stderr or r.stdout or "missing verified artifact")
        print(r.stdout.strip(), flush=True)

    linked = "examples/linked/main.sator"
    tree = "examples/checked64/tree.sator"
    fp = ["--binary64", "--contract", "examples/checked64/spec.sator",
          "--arg", "257", "--arg", "1.0000000000000002"]
    compile_one(linked, "main.wasm", "--contract", "examples/linked/spec.sator")
    compile_one(tree, "tree.wasm", *fp, "--result", "33153")
    print("both outputs generated with empty PATH and no prebuilt compiler", flush=True)
    compile_one(tree, "wrong.wasm", *fp, "--result", "33154", error="binary64 result mismatch")

    # Only now introduce a conventional bootstrap and a host engine.
    shutil.copyfile(ROOT / "tools/opera.mjs", tmp / "tools/opera.mjs")
    subprocess.run([opera, "bootstrap", "-o", tmp / "seed.wasm"], check=True, timeout=120)

    def reference(source, mode, out):
        subprocess.run([node, "tools/opera.mjs", "seed.wasm", source, mode, "-o", out],
                       cwd=tmp, env=env, check=True, timeout=120)
        return (tmp / out).read_bytes()

    for source, mode, output in [(linked, "--linked", "main.wasm"), (tree, "--binary64", "tree.wasm")]:
        if reference(source, mode, "node-" + output) != (tmp / output).read_bytes():
            raise SystemExit("Wasm compiler and Lean execution disagree")

    # Synthetic mutation: represent a Bool literal and result as U32. Both
    # are i32 in Wasm, so comparing only the final module cannot catch it.
    (tmp / "bit.sator").write_text("def main(): Bool\n  true\nend\n")
    original = reference("bit.sator", "--linked", "bit.wasm")
    reader = tmp / "opera/scalar.sator"
    mutant = reader.read_text().replace("code[at] = tag", "code[at] = select(tag == 1, 0, tag)")
    mutant = mutant.replace("result[4] = select(p[f + 2] == 0, 1, 0)", "result[4] = 0")
    reader.write_text(mutant)
    if reference("bit.sator", "--linked", "word.wasm") != original:
        raise SystemExit("synthetic MIR mutation changed Wasm")
    print("synthetic Bool to U32 substitution kept identical Wasm", flush=True)
    compile_one("bit.sator", "changed.wasm", error="OPERA MIR disagrees with linked source")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(sys.argv[1]).resolve(), Path(tmp))
