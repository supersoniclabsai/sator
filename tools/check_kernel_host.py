"""Review the bootstrap compiler and each of its SATOR-written pipeline stages."""
from pathlib import Path
import subprocess
import sys
import tempfile

from verify import ROOT, verifier


def main(tenet, tmp):
    compiler, scalar, floating, writer = [
        ROOT / "opera" / (name + ".sator") for name in ("compiler", "scalar", "float", "wasm")]
    seed = tmp / "seed.wasm"
    subprocess.run([tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", seed], check=True)

    def compile_with(module, stem, sources, entry="compile"):
        src = tmp / (stem + ".sator")
        src.write_bytes(b"\n".join(p.read_bytes() for p in sources))
        image = tmp / (stem + ".wasm")
        subprocess.run(["node", ROOT / "tools/opera.mjs", module, src, "--entry", entry,
                        "-o", image], check=True, timeout=90)
        return image

    with verifier(kernel=True) as review:
        def check(label, src, entry, module, reason=None):
            result = review(None, entry, src, [], wasm=module)
            if reason:
                if not result.returncode or reason not in result.stdout or "TENET_ACCEPT" in result.stdout:
                    raise SystemExit(f"{label}: expected rejection for {reason}, got {result.stdout}")
            else:
                count = sum(p.read_bytes().count(b"kernel def ") for p in src)
                if result.returncode or result.stdout != f"TENET_ACCEPT kernel-wasm {count}\n":
                    raise SystemExit(f"{label}: missing verdict for {count} functions, got {result.stdout}")
            print(label, result.returncode, result.stdout.strip(), flush=True)

        check("seed", [compiler], "compile", seed)
        second = compile_with(seed, "second", [compiler])
        check("second", [compiler], "compile", second)
        third = compile_with(second, "third", [compiler])
        check("third", [compiler], "compile", third)
        if not seed.read_bytes() == second.read_bytes() == third.read_bytes():
            raise SystemExit("different bootstrap generations")
        for name, sources, entry in [("writer", [writer], "compile"),
                                     ("scalar", [compiler, scalar], "lower"),
                                     ("binary64", [compiler, floating], "lower64")]:
            image = compile_with(third, name, sources, entry)
            check(name, sources, entry, image)

        def fixture(name, text):
            file = tmp / (name + ".sator")
            file.write_text(text, encoding="utf8")
            return file

        # Synthetic adversarial pair. Change a private helper, keep the same
        # entry ABI and independently obtain a valid module for each program.
        edited = fixture("modified", compiler.read_text().replace("h * 31", "h * 29"))
        other = compile_with(third, "alternative", [edited])
        if other.read_bytes() == seed.read_bytes():
            raise SystemExit("synthetic mutation did not alter the compiler")
        check("synthetic alternate compiler", [edited], "compile", other)
        mismatch = "kernel Wasm artifact mismatch"
        check("synthetic wrong source", [edited], "compile", seed, mismatch)
        check("synthetic wrong module", [compiler], "compile", other, mismatch)
        check("synthetic wrong entry", [compiler], "intern", third, mismatch)
        damaged = tmp / "damaged.wasm"
        damaged.write_bytes(third.read_bytes() + b"\x00")
        check("synthetic trailing byte", [compiler], "compile", damaged, mismatch)
        for name, source, reason in [
            ("alias", """kernel def use(a: Mut(U32), b: U32): U32
  return b
end
kernel def main(a: Mut(U32)): U32
  return use(a, a[0])
end""", "overlapping borrow"),
            ("counter", """kernel def main(): Unit
  for i in 0...2
    i = 1
  end
end""", "invalid reassignment"),
            ("missing", """kernel def main(flag: Bool): U32
  if flag
    return 1
  end
end""", "missing return"),
            ("escape", """kernel def main(x: Array(U32)): Array(U32)
  return x
end""", "return of borrowed buffer"),
            ("unsupported", "kernel def main(x: F64): F64\n  return x\nend", "unsupported kernel type"),
        ]:
            check("synthetic " + name, [fixture(name, source)], "main", third, reason)

    cmd = [tenet, "verify", compiler, "--kernel", "--entry", "compile", "--wasm", third]
    relay = subprocess.check_output(cmd, text=True, timeout=240)
    count = compiler.read_bytes().count(b"kernel def ")
    if relay != f"checked kernel compile ({count} functions, exact Wasm translation)\n":
        raise SystemExit(f"unexpected relay verdict: {relay}")
    print(relay, end="")
    for flag in [["--contract", compiler], ["--evidence", tmp], ["--result", "1"], ["--binary64"]]:
        rejected = subprocess.run([*cmd, *flag], capture_output=True, text=True)
        if not rejected.returncode or "--kernel requires only" not in rejected.stderr:
            raise SystemExit(f"missing rejection for {flag}")
        print("synthetic incompatible option", flag[0], rejected.returncode)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        main(Path(sys.argv[1]).resolve(), Path(directory))
