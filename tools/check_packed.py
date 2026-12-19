"""Cross-check synthetic packed U32 literals in Rust, SATOR and Lean."""
from pathlib import Path
import subprocess
import sys
import tempfile

from verify import ROOT, verifier


def main(tenet, tmp):
    seed = tmp / "compiler.wasm"
    subprocess.run([tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", seed], check=True)
    src = tmp / "literal.sator"
    wasm = tmp / "literal.wasm"
    with verifier(kernel=True) as review:
        for i, text in enumerate(['"a"', '"ab"', '"# c"', '"~!# "', '""', '"abcde"', '"\\n"', '"á"', '"abc', '"\t"']):
            src.write_text(f'kernel def main(): U32\n  return {text}\nend\n', encoding="utf8")
            good = i < 4
            rust = subprocess.run([tenet.with_name("sator" + tenet.suffix), "run" if good else "check", src],
                                  capture_output=True, text=True, timeout=60)
            target = tmp / f"bad{i}.wasm" if not good else wasm
            node = subprocess.run(["node", ROOT / "tools/opera.mjs", seed, src, "--entry", "main", "-o", target],
                                  capture_output=True, text=True, timeout=60)
            lean = review(None, "main", [src], [], wasm=wasm)
            if good:
                word = int.from_bytes(text[1:-1].encode(), "big")
                if (rust.returncode or rust.stdout.strip() != str(word) or node.returncode
                        or lean.returncode or lean.stdout != "TENET_ACCEPT kernel-wasm 1\n"):
                    raise SystemExit((text, rust, node, lean))
                if i < 3:
                    wasm.rename(tmp / f"good{i}.wasm")
            elif (not rust.returncode or not node.returncode or target.exists() or not lean.returncode
                  or "packed" not in lean.stdout or "TENET_ACCEPT" in lean.stdout):
                raise SystemExit((text, rust, node, lean))
            print("synthetic", repr(text), rust.returncode, node.returncode, lean.returncode, lean.stdout.strip())


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        main(Path(sys.argv[1]).resolve(), Path(directory))
