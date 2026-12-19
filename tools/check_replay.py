"""Distinguish a correct translation from a compiler that reproduces itself."""
from pathlib import Path
import subprocess
import sys
import tempfile

from verify import ROOT, verifier


def main(tenet, tmp):
    source = ROOT / "opera/compiler.sator"
    seed = tmp / "seed.wasm"
    subprocess.run([tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", seed], check=True)

    def compile_with_seed(src, image):
        subprocess.run(["node", ROOT / "tools/opera.mjs", seed, src, "-o", image],
                       check=True, timeout=120)

    compiler = tmp / "second.wasm"
    compile_with_seed(source, compiler)
    if seed.read_bytes() != compiler.read_bytes():
        raise SystemExit("seed changed on recompilation")
    count = source.read_bytes().count(b"kernel def ")
    result = subprocess.check_output(
        [tenet, "verify", source, "--self-host", "--wasm", compiler], text=True, timeout=300)
    expected = (f"checked kernel compile ({count} functions, exact Wasm translation)\n"
                "Lean replay reproduced the compiler Wasm\n")
    if result != expected:
        raise SystemExit(f"missing CLI replay verdict: {result}")
    print(result, end="", flush=True)

    with verifier(kernel=True) as review:
        def check(label, src, image, *, replay=True, reason=None):
            result = review(None, "compile", [src], [], wasm=image, self_host=replay)
            if reason:
                if not result.returncode or reason not in result.stdout or "TENET_ACCEPT" in result.stdout:
                    raise SystemExit(f"{label}: expected {reason}, got {result.stdout}")
            else:
                n = src.read_bytes().count(b"kernel def ")
                kind = "self-host" if replay else "kernel-wasm"
                if result.returncode or result.stdout != f"TENET_ACCEPT {kind} {n}\n":
                    raise SystemExit(f"{label}: {result.stdout}")
            print(label, result.returncode, result.stdout.strip(), flush=True)

        check("standalone compiler", source, compiler)
        # Synthetic compiler that emits the wrong module header. The good seed
        # correctly compiles this changed program. Only replay catches its bug.
        changed = tmp / "changed.sator"
        changed.write_bytes(source.read_bytes().replace(b"put(out, 0x61)", b"put(out, 0x62)"))
        wrong = tmp / "changed.wasm"
        compile_with_seed(changed, wrong)
        if wrong.read_bytes() == compiler.read_bytes():
            raise SystemExit("unchanged compiler fixture")
        check("synthetic exact translation", changed, wrong, replay=False)
        check("synthetic broken compiler", changed, wrong, reason="did not reproduce its own Wasm")
        check("synthetic source swap", changed, compiler, reason="kernel Wasm artifact mismatch")
        check("synthetic module swap", source, wrong, reason="kernel Wasm artifact mismatch")

        for name, text in [
            ("bounds", "return buffer(input[len(input)], 1)"),
            ("nonbyte", "return buffer(1, 256)"),
            ("empty", "return buffer(0, 0)"),
            ("overflow", "return buffer(0xffffffff, 42)"),
            ("recursion", "return compile(input)"),
        ]:
            src, image = tmp / (name + ".sator"), tmp / (name + ".wasm")
            src.write_text("kernel def compile(input: Array(U32)): Array(U32)\n  "
                           + text + "\nend\n", encoding="utf8")
            compile_with_seed(src, image)
            check("synthetic " + name, src, image, reason="compiler replay trapped")

    for bad in [["--entry", "scan"], [source], ["--contract", source], ["--binary64"],
                ["--evidence", tmp], ["--result", "0"]]:
        result = subprocess.run([tenet, "verify", source, "--self-host", "--wasm", compiler, *bad],
                                capture_output=True, text=True, timeout=30)
        if not result.returncode or "--self-host requires" not in result.stderr:
            raise SystemExit(f"unexpected result for {bad}: {result}")
    print("6 synthetic incompatible requests rejected")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        main(Path(sys.argv[1]).resolve(), Path(directory))
