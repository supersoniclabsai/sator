"""Exercise binary64 source replay on the repository tree and synthetic mutations."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from verify import ROOT, verifier


def main(tenet, tmp):
    runner = tenet.with_name("sator" + tenet.suffix)
    tree = ROOT / "examples/checked64/tree.sator"
    law = ROOT / "examples/checked64/spec.sator"
    args = ["257", "1.0000000000000002"]

    def fixture(name, text):
        path = tmp / f"{name}.sator"
        path.write_text(text, encoding="utf8")
        return path

    def emit(name, source, spec=None):
        directory = tmp / name
        specs = ["--contract", spec] if spec else []
        subprocess.run([tenet, "evidence", source, "--binary64", *specs, "-o", directory],
                       check=True, stdout=subprocess.PIPE)
        return directory

    bundle = emit("tree", tree, law)
    if b"fork_join(|| f0(" not in (bundle / "module.rs").read_bytes():
        raise SystemExit("expected the actual recursive fork/join emitter")
    cli = subprocess.check_output([tenet, "verify", tree, "--binary64", "--contract", law,
                                   "--evidence", bundle, "--result", "33153", "--", *args],
                                  text=True)
    if cli != "checked binary64 main for this invocation (1 contract, Rust source)\n":
        raise SystemExit(f"unexpected CLI response {cli!r}")
    print(cli.strip(), flush=True)
    for threads in ("1", "4"):
        result = subprocess.check_output([runner, "run", tree, "--check-f64", "--contract",
                                          law, "--", *args], env=dict(os.environ, ROTAS_THREADS=threads),
                                         text=True)
        if result != "33153\n":
            raise SystemExit(f"wrong tree result on {threads} thread(s)")
        print("ROTAS_THREADS", threads, "tree result", result.strip(), flush=True)

    # A false clause must stop execution before the host compiler starts.
    false = fixture("false", law.read_text().replace("==", "!="))
    bad = subprocess.run([runner, "run", tree, "--check-f64", "--contract", false, "--", *args],
                         env=dict(os.environ, SATOR_RUSTC=str(tmp / "must-not-launch")),
                         capture_output=True, text=True)
    if bad.returncode == 0 or bad.stdout or "contract false" not in bad.stderr:
        raise SystemExit(f"failed preflight: {bad}")
    print("synthetic false contract stopped before compilation", flush=True)

    with verifier(binary64=True) as verify:
        count = 0

        def check(label, src, data, value, inputs=(), spec=None, error=None):
            nonlocal count
            result = verify(data, "main", [src], [spec] if spec else [], (value, inputs))
            if error:
                ok = (result.returncode != 0 and error in result.stdout
                      and "TENET_ACCEPT" not in result.stdout)
            else:
                ok = (result.returncode == 0 and
                      result.stdout == f"TENET_ACCEPT binary64 {int(spec is not None)}\n")
            print(label, result.returncode, result.stdout.strip(), flush=True)
            if not ok:
                raise SystemExit(f"{label}: unexpected verdict")
            count += 1

        check("tree", tree, bundle, 33153, args, law)
        check("synthetic wrong result", tree, bundle, 33152, args, law, "result mismatch")
        check("synthetic changed step", tree, bundle, 32896, [257, 1], law, "contract false")
        check("synthetic changed law", tree, bundle, 33153, args, false, "contract or IR mismatch")
        changed = fixture("changed", tree.read_text().replace("step - 1.0f64", "step - 0.0f64"))
        check("synthetic changed source", changed, bundle, 33153, args, law, "contract or IR mismatch")
        for field in ["sources", "contracts", "source.ir", "module.rs"]:
            bad = shutil.copytree(bundle, tmp / f"tamper-{field}")
            path = bad / field
            path.write_bytes(path.read_bytes() + b" ")
            check(f"synthetic edited {field}", tree, bad, 33153, args, law,
                  "artifact mismatch" if field == "module.rs" else "contract or IR mismatch")
        extra = shutil.copytree(bundle, tmp / "extra")
        (extra / "proof.lean").write_text("axiom forged : False\n")
        check("synthetic extra Lean file", tree, extra, 33153, args, law, "unexpected or missing")

        # Same output on this input, but a different program and Rust module.
        plus = fixture("plus", "kernel def main(x:F64):F64\n return x + 1.0f64\nend\n")
        times = fixture("times", "kernel def main(x:F64):F64\n return x * 2.0f64\nend\n")
        one = emit("one", plus)
        two = emit("two", times)
        check("synthetic addition", plus, one, 2, [1])
        check("synthetic multiplication", times, two, 2, [1])
        shutil.copyfile(one / "sources", two / "sources")
        check("synthetic rebound wrong tree", plus, two, 2, [1], error="contract or IR mismatch")
        shutil.copyfile(one / "source.ir", two / "source.ir")
        check("synthetic wrong Rust, same result", plus, two, 2, [1], error="artifact mismatch")

        identity = fixture("identity", "kernel def main(x:F64):F64\n return x\nend\n")
        raw = emit("raw", identity)
        for value in ["-0", "5e-324", "-inf", "NaN", "1.0000000000000002"]:
            check("synthetic identity " + value, identity, raw, value, [value])
        check("synthetic zero sign", identity, raw, "0", ["-0"], error="result mismatch")
        check("synthetic one ulp", identity, raw, "1", ["1.0000000000000002"], error="result mismatch")
        check("synthetic arity", identity, raw, "0", [], error="argument mismatch")
        check("synthetic bad exponent", identity, raw, "0", ["1e+-2"], error="argument mismatch")

        tests = [
            ("literal", "F64(1.0000000000000002) - 1.0_f64", "2.220446049250313e-16"),
            ("root", "sqrt(abs(-9.0f64)) % 2.0f64", "1"),
            ("infinity", "1.0f64 / -0.0f64", "-inf"),
            ("tiny", "as_double(1, 0) * 1.5f64", "1e-323"),
            ("zero", "min(-0.0f64, 0.0f64)", "-0"),
            ("nan", "max(0.0f64 / 0.0f64, -1.0f64)", "-1"),
        ]
        for name, expr, expected in tests:
            path = fixture(name, f"kernel def main(): F64\n return {expr}\nend\n")
            data = emit(name, path)
            check("synthetic " + name, path, data, expected)

        logic = fixture("logic", """kernel def main(x:F64, b:Bool):Bool
  nan = as_double(123, 0x7ff00000)
  z = select(b, x, F64(2))
  return bits_lo(nan) == 0 && bits_hi(nan) == 0x7ff80000 && z <= 2.0f64 && !b
end
""")
        data = emit("logic", logic)
        check("synthetic payload and Bool", logic, data, 1, [3, 0])
        check("synthetic invalid Bool", logic, data, 0, [3, 2], error="argument mismatch")
        recurse = fixture("loop", "kernel def main(x:F64):F64\n return main(x)\nend\n")
        check("synthetic nontermination", recurse, emit("loop", recurse), 0, [0],
              error="call depth exceeded")
        reserved = fixture("reserved", "kernel def main(bits64:F64):F64\n return bits64\nend\n")
        check("synthetic reserved identifier", reserved, raw, 1, [1], error="expected identifier")
        print(count, "independent binary64 checks passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="sator-double-") as tmp:
        main(Path(sys.argv[1]).resolve(strict=True), Path(tmp))
