"""Check the binary64 PTX writer and register model. No CUDA device required."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from check_float_wasm import LOGIC, NODE
from verify import ROOT, verifier


def standalone(tmp, source, law, args, expected):
    """Run the SATOR pipeline from source and inject a synthetic compiler fault."""
    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not lean:
        raise SystemExit("Lean required")
    empty = tmp / "empty"
    empty.mkdir()
    env = dict(os.environ, PATH=str(empty), SATOR_LEAN=lean, SATOR_RUSTC=str(empty / "rustc"))
    for name in ["lean-toolchain", "tools/compile_sator.py", "tools/verify.py",
                 "verifier/FloatMain.lean", "verifier/CompileMain.lean",
                 "opera/compiler.sator", "opera/float.sator", "opera/text.sator", "opera/ptx64.sator"]:
        (tmp / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, tmp / name)
    (tmp / "proof").mkdir()
    for src in (ROOT / "proof").glob("*.lean"):
        shutil.copyfile(src, tmp / "proof" / src.name)
    cmd = [sys.executable, "tools/compile_sator.py", source, "--contract", law, "--binary64", "--ptx",
           "--arg", args[0], "--arg", args[1], "--result", "33153", "-o"]
    subprocess.run([*cmd, "checked.ptx"], cwd=tmp, env=env, check=True, timeout=480)
    if (tmp / "checked.ptx").read_bytes() != expected.read_bytes():
        raise SystemExit("different PTX from source-only and Wasm-hosted SATOR")
    writer = tmp / "opera/ptx64.sator"
    content = writer.read_text()
    choice = 'select(op == 0xa0, "add",'
    if content.count(choice) != 1:
        raise SystemExit("expected a single floating addition choice")
    writer.write_text(content.replace(choice, choice.replace('"add"', '"sub"')))
    bad = subprocess.run([*cmd, "wrong.ptx"], cwd=tmp, env=env, text=True, capture_output=True, timeout=480)
    if not bad.returncode or "binary64 PTX artifact" not in bad.stderr or (tmp / "wrong.ptx").exists():
        raise SystemExit(f"unexpected synthetic compiler fault outcome: {bad}")
    print("synthetic faulty writer", bad.returncode, bad.stderr.strip(), "output absent", flush=True)


def main(tenet, tmp):
    def run(*cmd):
        subprocess.run(cmd, cwd=tmp, check=True, timeout=300)

    driver = ROOT / "tools/opera.mjs"
    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    parts = [ROOT / "opera/text.sator", ROOT / "opera/ptx64.sator"]
    (tmp / "writer.sator").write_bytes(b"\n".join(path.read_bytes() for path in parts))
    run("node", driver, "seed.wasm", "writer.sator", "-o", "writer.wasm")
    run(tenet, "verify", *parts, "--kernel", "--entry", "compile", "--wasm", "writer.wasm")

    def build(source):
        wasm, ptx = [tmp / (source.stem + ext) for ext in [".wasm", ".ptx"]]
        run("node", driver, "seed.wasm", source, "--binary64", "-o", wasm)
        run("node", driver, "seed.wasm", source, "--binary64", "--ptx", "-o", ptx)
        return wasm, ptx

    def fixture(name, text):
        path = tmp / (name + ".sator")
        path.write_text(text, encoding="ascii")
        return path

    tree = ROOT / "examples/checked64/tree.sator"
    law = tree.with_name("spec.sator")
    args = ["257", "1.0000000000000002"]
    wasm, ptx = build(tree)
    run(tenet, "verify", tree, "--contract", law, "--binary64", "--ptx", ptx, "--wasm", wasm,
        "--result", "33153", "--", *args)
    binary = "kernel def main(x: F64, y: F64): F64\n  return {}\nend\n"
    add = fixture("add", binary.format("x + y"))
    mul = fixture("mul", binary.format("x * y"))
    signed = fixture("signed", binary.format("max(x, y)"))
    logic = fixture("logic", LOGIC)
    with verifier(binary64=True) as verify:
        def review(src, laws, inputs, value, intermediate, image, error=None):
            result = verify(None, "main", [src], laws, (value, inputs), wasm=intermediate, ptx=image)
            if error:
                if not result.returncode or error not in result.stdout:
                    raise SystemExit(f"expected {error}, got {result}")
            elif result.returncode or result.stdout != f"TENET_ACCEPT direct-binary64-ptx {len(laws)}\n":
                raise SystemExit(f"unexpected verdict: {result}")
            print("synthetic" if error or src != tree else "recursive", src.name, image.name, inputs,
                  value, result.returncode, result.stdout.strip(), flush=True)

        review(tree, [law], args, "33153", None, ptx)
        false = fixture("wrong", "law wrong(n: U32, step: F64)\n  main(n, step) == 0.0f64\nend\n")
        review(tree, [false], args, "33153", wasm, ptx, "binary64 contract false")
        review(tree, [law], args, "33154", wasm, ptx, "binary64 result mismatch")
        pair = ["2", "2"]
        artifacts = {}
        for src, cases in [(add, [(pair, "4")]), (mul, [(pair, "4")]),
                           (signed, [(["-0", "0"], "-0"), (["0", "-0"], "0"), (["NaN", "NaN"], "NaN")]),
                           (logic, [(["9", "1", "0"], "1"), (["9", "0", "0"], "1")])]:
            module, image = artifacts[src] = build(src)
            for inputs, value in cases:
                actual = subprocess.check_output(["node", "-e", NODE, module, "main", "double", *inputs],
                                                 text=True, timeout=30).strip()
                if actual != value:
                    raise SystemExit(f"synthetic {src.name}: expected {value}, got {actual}")
                review(src, [], inputs, value, module, image)
        a, ap = artifacts[add]
        m, mp = artifacts[mul]
        error = "binary64 PTX artifact"
        # Each complete translation just passed on the same inputs and the same answer.
        review(add, [], pair, "4", m, ap, "binary64 Wasm artifact mismatch")
        review(add, [], pair, "4", a, mp, error)
        review(mul, [], pair, "4", None, ap, error)
        for name, before, after in [
            ("operation", b"add.rn.f64", b"sub.rn.f64"), ("inactive", b"@%p ret;", b"@!%p ret;"),
            ("output", b"st.global.b64 [%addr], %rv;", b"st.global.b64 [%addr], %s0;"),
            ("payload", b"", b"\n#eval IO.println 1\n"),
        ]:
            original = ap.read_bytes()
            changed = original.replace(before, after, 1) if before else original + after
            if changed == original:
                raise SystemExit(f"synthetic {name} mutation had no effect")
            bad = tmp / (name + ".ptx")
            bad.write_bytes(changed)
            review(add, [], pair, "4", a, bad, error)
    standalone(tmp, tree, law, args, ptx)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="opera-ptx64-") as tmp:
        main(Path(sys.argv[1]).resolve(strict=True), Path(tmp))
