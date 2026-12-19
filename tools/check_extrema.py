"""Compare the extrema verdicts with Node on synthetic input pairs."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from check_all_inputs import NODE
from check_soft64 import OPS, SIGN, cases, oracle
from verify import ROOT, verifier


def main(tmp, tenet):
    def run(*cmd):
        subprocess.run(cmd, cwd=tmp, timeout=300, check=True)

    def execute(wasm, entry, payload):
        return subprocess.check_output(["node", "-e", NODE, wasm, entry], input=payload, timeout=60)

    host = ROOT / "tools/opera.mjs"
    src = ROOT / "examples/extrema64/main.sator"
    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    run(sys.executable, ROOT / "tools/assemble_opera.py", "--portable", "-o", "full.sator")
    run("node", host, "seed.wasm", "full.sator", "-o", "full.wasm")
    rows = list(cases())
    payload = b"".join(struct.pack("<QQ", a, b) for a, b, _ in rows)
    expected = [oracle(*row) for row in rows]
    with verifier(binary64=True) as check:
        def reject(source, wasm):
            proc = check(None, "main", [source], [], wasm=wasm, all_inputs=True)
            if not proc.returncode or "expected a matching F64 Wasm entry" not in proc.stdout or "TENET_ACCEPT" in proc.stdout:
                raise SystemExit(f"unexpected extrema acceptance {proc}")
            print("synthetic rejection", source.name, wasm.name, proc.returncode, flush=True)

        for entry, op in (("main", "min"), ("greater", "max")):
            wasm = tmp / (entry + ".wasm")
            run("node", host, "full.wasm", src, "--portable", "--binary64", "--entry", entry, "-o", wasm)
            proc = check(None, entry, [src], [], wasm=wasm, all_inputs=True)
            if proc.returncode or proc.stdout != "TENET_ACCEPT binary64-all-inputs 0\n":
                raise SystemExit(f"unexpected extrema rejection {proc}")
            wanted = b"".join(struct.pack("<Q", row[OPS.index(op)]) for row in expected)
            if execute(wasm, entry, payload) != wanted:
                raise SystemExit(f"unexpected {op} output bits")
            print(op, "Lean all-input translation and", len(rows), "synthetic Node pairs passed", flush=True)

        original = tmp / "main.wasm"
        # Strict less-than instead of less-or-equal changes the tie rule.
        raw = original.read_bytes()
        pattern = bytes.fromhex("20022003652003200362721b")
        if raw.count(pattern) != 1:
            raise SystemExit("missing unique min comparison")
        changed = tmp / "strict.wasm"
        start = raw.index(pattern) + 4
        changed.write_bytes(raw[:start] + b"\x63" + raw[start+1:])
        pair = struct.pack("<QQ", SIGN, 0)
        if execute(original, "main", pair) != struct.pack("<Q", SIGN):
            raise SystemExit("expected negative zero")
        if execute(changed, "main", pair) != struct.pack("<Q", 0):
            raise SystemExit("synthetic strict comparison did not change the sign of zero")
        reject(src, changed)
        wrong = tmp / "other.sator"
        wrong.write_text(src.read_text().replace("min(x, y)", "max(x, y)"))
        reject(wrong, original)
    run(tenet, "verify", src, "--binary64", "--all-inputs", "--entry", "greater",
        "--wasm", "greater.wasm", "--unified-wasm", "full.wasm")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="tenet-extrema-") as folder:
        main(Path(folder), Path(sys.argv[1]).resolve(strict=True))
