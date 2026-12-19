"""End-to-end adversarial tests using real bundles and synthetic scalar fixtures."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from verify import ROOT, verifier

TENET = Path(sys.argv[1] if len(sys.argv) > 1 else "target/debug/tenet").resolve(strict=True)


def main(tmp):
    def fixture(name, text):
        path = tmp / (name + ".sator")
        path.write_text(text, encoding="utf8")
        return path

    def emit(name, sources, specs, *args):
        directory = tmp / name
        flags = [x for p in specs for x in ("--contract", p)]
        subprocess.run([TENET, "evidence", *sources, *flags, *args, "-o", directory],
                       check=True, stdout=subprocess.PIPE)
        return directory

    src = fixture("plus", "def main(x: U32): U32\n  x + 1\nend\n")
    other = fixture("minus", "def main(x: U32): U32\n  x - 1\nend\n")
    spec = fixture("spec", "law changes(x: U32)\n  main(x) != x\nend\n")
    alt = fixture("alt", "law changes(x: U32)\n  main(x) == x\nend\n")
    a = emit("a", [src], [spec])
    b = emit("b", [other], [spec])
    bad = emit("false", [src], [alt])

    def copy(name, original=a):
        return shutil.copytree(original, tmp / name)

    # Exercise the public relay too, with an original path and no generated Lean.
    for directory, ok in [(a, True), (b, False)]:
        result = subprocess.run([TENET, "verify", src, "--contract", spec, "--evidence", directory],
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print("CLI", result.stdout.strip(), flush=True)
        if ok:
            if result.returncode or result.stdout.strip() != "verified scalar main (1 law, 9 artifacts)":
                raise AssertionError(result)
        elif not result.returncode or "binding mismatch" not in result.stdout:
            raise AssertionError(result)

    with verifier() as verify:
        count = 0

        def check(label, directory=a, sources=(src,), contracts=(spec,), error=None, entry="main", laws=1):
            nonlocal count
            p = verify(directory, entry, sources, contracts)
            print(label, p.returncode, p.stdout.splitlines()[:1], flush=True)
            if error is None:
                if p.returncode or p.stdout != f"TENET_ACCEPT scalar {laws}\n":
                    raise AssertionError(p.stdout)
            elif not p.returncode or error not in p.stdout or "TENET_ACCEPT" in p.stdout:
                raise AssertionError(p.stdout)
            count += 1

        check("plus")
        check("minus also satisfies the reviewed contract", b, [other])
        check("source changed", sources=[other], error="binding mismatch")
        check("contract changed", contracts=[alt], error="binding mismatch")
        check("false law with matching evidence", bad, contracts=[alt], error="kernel replay failed")
        wrong = copy("wrong", b)
        shutil.copyfile(a / "sources", wrong / "sources")
        check("valid proof for wrong program, forged snapshot", wrong, error="binding mismatch")
        shutil.copyfile(a / "source.ir", wrong / "source.ir")
        (wrong / "proof").write_bytes((b / "proof").read_bytes().replace(
            (b / "source.ir").read_bytes(), (a / "source.ir").read_bytes()))
        check("wrong target, matching binaries and rebound proof", wrong, error="kernel replay failed")
        mutated = copy("contract")
        shutil.copyfile(bad / "contracts", mutated / "contracts")
        check("forged contract snapshot", mutated, contracts=[alt], error="binding mismatch")
        check("other entry", entry="other", error="unknown scalar entry")
        for name in ["source.ir", "target.ir", "proof", "body.x86", "linux.o", "windows.obj",
                     "linux.elf", "windows.exe", "module.wasm", "module.c", "module.v", "module.ptx"]:
            d = copy("flip-" + name)
            content = bytearray((d / name).read_bytes())
            content[-1] ^= 1
            (d / name).write_bytes(content)
            check("flip " + name, d, error="binding mismatch" if name in
                  ("source.ir", "target.ir", "proof") else "artifact mismatch")
        d = copy("hint")
        header, rest = (d / "proof").read_bytes().split(b"\n", 1)
        (d / "proof").write_bytes(header + b"0\n" + rest)
        check("unconsumed register hint", d, error="artifact mismatch")
        d = copy("code")
        (d / "proof").write_text("import Lean\naxiom accept : False\n")
        check("Lean as evidence", d, error="invalid proof plan")
        d = copy("extra")
        (d / "proof.lean").write_text("import Lean\n")
        check("extra file", d, error="unexpected or missing")
        (d / "proof.lean").unlink()
        (d / "module.v").unlink()
        check("missing file", d, error="unexpected or missing")
        cycle = fixture("cycle", "def main(x: U32): U32\n  main(x)\nend\n")
        check("cycle", sources=[cycle], error="recursive scalar calls")
        check("unsupported F64", sources=[ROOT / "examples/f64.sator"], error="unsupported")
        check("empty contract", contracts=[fixture("empty", "# empty\n")], error="empty contract")
        check("inline laws", emit("soma", [ROOT / "examples/soma.sator"], []),
              [ROOT / "examples/soma.sator"], [])
        caller = fixture("caller", """def main(x: U4, c: Bool): U4
  a = step(x)
  if c
    a
  else
    step(x)
  end
end
""")
        helper = fixture("helper", "def step(v: U4): U4\n  (v << 1) | (v >> 3)\nend\n")
        laws = fixture("laws", """law rotate(x: U4, c: Bool)
  main(x, c) == step(x)
end
law zero()
  main(0, false) == 0
end
""")
        check("stack, separate files, masks, shifts, shared calls, Bool, two laws",
              emit("multi", [caller, helper], [laws], "--no-opt"), [caller, helper], [laws], laws=2)
        pure = fixture("pure", """kernel def main(x: U32, flag: Bool): U32
  y = inc(x)
  if flag && x < y
    return y
  else
    return x
  end
end

kernel def inc(x: U32): U32
  return x + 1
end
""")
        monotone = fixture("monotone", """law monotone(x: U32, flag: Bool)
  main(x, flag) >= x
end
""")
        check("pure kernel", emit("kernel", [pure], [monotone]), [pure], [monotone])
        mutable = fixture("mutable", """kernel def main(x: U32): U32
  x = x + 1
  return x
end
""")
        check("mutable kernel", sources=[mutable], error="duplicate binding")
        dot = fixture("dot", """def main(x: U8, y: U8, z: U8, w: U8): U17
  U17(x) * U17(y) + U17(z) * U17(w)
end
law widened(x: U8, y: U8, z: U8, w: U8)
  U32(main(x, y, z, w)) == U32(x) * U32(y) + U32(z) * U32(w)
end
law product_bound(x: U8, y: U8)
  U32(x) * U32(y) < 65536
end
""")
        check("widened products and masks", emit("dot", [dot], []), [dot], [], laws=2)
        registers = ROOT / "tests/support/registers.sator"
        for name in ("pressure", "spill"):
            check(name, emit(name, [registers], [], "--entry", name),
                  [registers], [], entry=name, laws=0)
        ripple = ROOT / "examples/adder/ripple.sator"
        contract = ROOT / "examples/adder/spec.sator"
        check("512 adder rows", emit("adder", [ripple], [contract], "--entry", "ripple"),
              [ripple], [contract], entry="ripple")
        print(f"{count} independent checks and 2 CLI checks passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="tenet-test-") as tmp:
        main(Path(tmp))
