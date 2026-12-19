"""Standalone self-compilation, execution and binary64 review without a Rust bundle."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from check_float_wasm import NODE
from verify import ROOT, verifier


def main(tenet, tmp):
    # After the seed, use a workspace without Rust sources or a toolchain on PATH.
    seed = tmp / "seed.wasm"
    subprocess.run([tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", seed], check=True)
    node = shutil.which("node")
    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not node or not lean:
        raise SystemExit("expected Node and Lean")
    empty = tmp / "empty"
    empty.mkdir()
    env = dict(os.environ, PATH=str(empty), SATOR_LEAN=lean, SATOR_RUSTC=str(empty / "rustc"))
    for file in ["lean-toolchain", "tools/verify.py", "tools/opera.mjs", "verifier/FloatMain.lean",
                 "opera/compiler.sator", "opera/float.sator", "examples/checked64/tree.sator",
                 "examples/checked64/spec.sator"]:
        (tmp / file).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / file, tmp / file)
    shutil.copytree(ROOT / "proof", tmp / "proof", ignore=shutil.ignore_patterns("*.olean", ".lake"))

    def run(*cmd):
        return subprocess.check_output(cmd, cwd=tmp, env=env, text=True, timeout=240).strip()

    program = tmp / "examples/checked64/tree.sator"
    law = program.with_name("spec.sator")
    args = ["257", "1.0000000000000002"]
    compiler = tmp / "second.wasm"
    run(node, "tools/opera.mjs", seed, "opera/compiler.sator", "-o", compiler)
    if compiler.read_bytes() != seed.read_bytes():
        raise SystemExit("standalone recompilation changed the compiler")
    print("same compiler bytes after self-compilation with empty PATH", flush=True)

    def build(source, inputs):
        image = tmp / (source.stem + ".wasm")
        run(node, "tools/opera.mjs", compiler, source, "--binary64", "-o", image)
        return image, run(node, "-e", NODE, image, "main", "double", *inputs)

    image, answer = build(program, args)
    if answer != "33153":
        raise SystemExit("wrong recursive result")
    flags = [program, "--binary64", "--contract", law, "--wasm", image, "--result", answer]
    message = run(sys.executable, "tools/verify.py", *flags, "--arg", args[0], "--arg", args[1])
    if message != "TENET_ACCEPT direct-binary64-wasm 1":
        raise SystemExit(message or "missing standalone verdict")
    print("isolated reviewer", answer, message, flush=True)
    relay = run(tenet, "verify", *flags, "--", *args)
    if relay != "checked binary64 main for this invocation (1 contract, direct Wasm)":
        raise SystemExit(relay or "missing CLI verdict")
    print(relay, flush=True)

    # Synthetic mutations and two valid programs that agree on one input.
    def fixture(stem, text):
        path = tmp / (stem + ".sator")
        path.write_text(text, encoding="ascii")
        return path

    plus = fixture("plus", "kernel def main(x: F64): F64\n  return x + 1.0f64\nend\n")
    times = fixture("times", "kernel def main(x: F64): F64\n  return x * 2.0f64\nend\n")
    plus_image, x = build(plus, ["1"])
    times_image, y = build(times, ["1"])
    if x != "2" or y != x or plus_image.read_bytes() == times_image.read_bytes():
        raise SystemExit("invalid collision fixture")
    false_law = fixture("false", law.read_text().replace("==", "!="))
    damaged = tmp / "altered.wasm"
    damaged.write_bytes(image.read_bytes() + b"\0")
    with verifier(binary64=True) as review:
        def check(label, src, laws, value, inputs, artifact, reason=None):
            result = review(None, "main", [src], laws, (value, inputs), wasm=artifact)
            if reason:
                if not result.returncode or reason not in result.stdout or "TENET_ACCEPT" in result.stdout:
                    raise SystemExit(result.stdout or f"{label}: missing rejection")
            elif result.returncode or result.stdout != f"TENET_ACCEPT direct-binary64-wasm {len(laws)}\n":
                raise SystemExit(result.stdout or f"{label}: missing acceptance")
            print("synthetic", label, result.stdout.strip(), flush=True)

        check("addition", plus, [], x, ["1"], plus_image)
        check("multiplication", times, [], y, ["1"], times_image)
        check("different source, same observation", plus, [], y, ["1"], times_image, "Wasm artifact mismatch")
        check("trailing byte", program, [law], answer, args, damaged, "Wasm artifact mismatch")
        check("false law", program, [false_law], answer, args, image, "contract false")
        check("wrong answer", program, [law], "33152", args, image, "result mismatch")
        check("invalid argument", program, [law], answer, ["-1", "0"], image, "argument mismatch")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="direct-f64-") as tmp:
        main(Path(sys.argv[1]).resolve(strict=True), Path(tmp))
