"""Review SATOR's binary64 ELF writer and execute only trusted test programs."""
import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

from check_soft64 import bits, double, INF, NAN, oracle, SIGN
from verify import ROOT, verifier


RUN = """
import json, platform, subprocess
print("Linux host", platform.machine(), flush=True)
with open("cases.json") as f:
    cases = json.load(f)
for name, args, value in cases:
    result = subprocess.run(["./" + name, *map(str, args)], capture_output=True, timeout=10)
    expected = (2, b"", b"") if value is None else (0, (str(value) + chr(10)).encode(), b"")
    observed = (result.returncode, result.stdout, result.stderr)
    if observed != expected:
        raise SystemExit((name, args, observed, expected))
print("synthetic Linux x86-64 inputs passed", len(cases), "including",
      sum(v is None for _, _, v in cases), "exit-2 checks")
"""


def replay(tmp, lean, cases):
    # OS decimal parsing is outside the model. Keep every row of raw
    # natural numbers, including overflows, bad counts and kernel traps.
    rows = [(name, args, value) for name, args, value in cases
            if all(isinstance(x, int) and x >= 0 for x in args)]
    # This synthetic mutation is interpreted only in Lean. Turn addsd
    # into subsd to exercise decoding without the canonical byte gate.
    add = (tmp / "add.elf").read_bytes()
    index = add.index(bytes.fromhex("f2410f5807")) + 3
    (tmp / "mutant").write_bytes(add[:index] + b"\x5c" + add[index+1:])
    rows.append(("mutant", [bits(7.), bits(2.)], bits(5.)))
    env = dict(os.environ, LEAN_PATH=str(tmp))
    for module in ("Binary64", "Soft64", "FloatX86"):
        subprocess.run([lean, "-DwarningAsError=true", "-o", tmp / (module+".olean"), module+".lean"],
                       cwd=ROOT / "proof", env=env, check=True, timeout=120)
    data = "".join(" ".join([name, *map(str, args)]) + "\n" for name, args, _ in rows)
    result = subprocess.run([lean, "-DwarningAsError=true", "--run", ROOT / "verifier/X64Test.lean"],
                            cwd=tmp, env=env, check=True, input=data, text=True,
                            stdout=subprocess.PIPE, timeout=240)
    lines = result.stdout.splitlines()
    if len(lines) != len(rows):
        raise SystemExit(f"expected {len(rows)} decoded results, got {len(lines)}")
    for row, text in zip(rows, lines):
        expected = "trap" if row[2] is None else str(row[2])
        if text != expected:
            raise SystemExit(f"synthetic {row}: decoded {text}")
    print("synthetic decoded x86-64 groups passed", len(rows), "including mutated subsd", flush=True)


def main(tenet, tmp, container):
    def run(*cmd, env=None):
        subprocess.run(cmd, cwd=tmp, env=env, check=True, timeout=480)

    def fixture(name, source):
        path = tmp / (name + ".sator")
        path.write_text(source, encoding="ascii")
        return path

    def build(src):
        image = tmp / (src.stem + ".elf")
        run("node", ROOT / "tools/opera.mjs", "seed.wasm", src, "--binary64", "--elf", "-o", image)
        image.chmod(0o700)
        return image

    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    parts = [ROOT / "opera" / name for name in ("text.sator", "rtl64.sator", "elf64.sator")]
    (tmp / "writer.sator").write_bytes(b"\n".join(p.read_bytes() for p in parts))
    run("node", ROOT / "tools/opera.mjs", "seed.wasm", "writer.sator",
        "--entry", "executable", "-o", "writer.wasm")
    run(tenet, "verify", *parts, "--kernel", "--entry", "executable", "--wasm", "writer.wasm")

    source = ROOT / "examples/checked64/tree.sator"
    law = source.with_name("spec.sator")
    args = ["257", "1.0000000000000002"]
    tree = build(source)
    run("node", ROOT / "tools/opera.mjs", "seed.wasm", source, "--binary64", "-o", "tree.wasm")
    run(tenet, "verify", source, "--binary64", "--elf", tree, "--wasm", "tree.wasm",
        "--contract", law, "--result", "33153", "--", *args)
    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not lean:
        raise SystemExit("expected Lean")
    empty = tmp / "empty"
    empty.mkdir()
    run(sys.executable, ROOT / "tools/compile_sator.py", source, "--binary64", "--elf",
        "--contract", law, "--result", "33153", "--arg", args[0], "--arg", args[1], "-o", "checked",
        env=dict(os.environ, PATH=str(empty), SATOR_LEAN=lean, SATOR_RUSTC=str(empty / "rustc")))
    if (tmp / "checked").read_bytes() != tree.read_bytes():
        raise SystemExit("Lean execution and Node disagree on ELF bytes")
    print("same checked ELF with empty PATH", tree.stat().st_size, flush=True)

    # Synthetic test cases. Decimal argv words preserve every bit, even
    # when decimal floating-point text would lose the payload or sign.
    step = bits(float(args[1]))
    cases = [("checked", [n, step], bits(n*(n+1)/2)) for n in [0,1,2,7,257]]
    for invalid in [[], [1], [1,2,3], ["",0], [1,""], ["x",1], [-1,0], [1,"0 "],
                    [1 << 32,0], [0,1 << 64], [1,"999999999999999999999999"]]:
        cases.append(("checked", invalid, None))
    expr = "kernel def main(x: F64, y: F64): {}\n  return {}\nend\n"
    values = [0, SIGN, 1, SIGN+1, (1 << 52)-1, 1 << 52, bits(1.), bits(-1.),
              bits(1.)+1, bits(2.**32), INF-1, INF, SIGN+INF, NAN, INF+1, 2**64-1]
    programs = {}
    for name, op, idx in [("add","x + y",0), ("sub","x - y",1), ("mul","x * y",2),
                          ("div","x / y",3), ("sqrt","sqrt(x)",5), ("min","min(x, y)",6),
                          ("max","max(x, y)",7), ("word","word(x)",12)]:
        src = fixture(name, expr.format("U32" if name == "word" else "F64", op))
        image = build(src)
        programs[name] = (src, image)
        for a in values:
            for b in (values[:1] if name in ("word", "sqrt") else values):
                cases.append((image.name, [a, b], oracle(a, b, "0")[idx]))
    comparisons = ["==", "!=", "<", ">", "<=", ">="]
    flags = " | ".join(f"select(x {op} y, {1 << i}, 0)" for i, op in enumerate(comparisons))
    pred = fixture("pred", expr.format("U32", flags))
    cmp_file = build(pred)
    for a in values:
        for b in values:
            x, y = double(a), double(b)
            flags = [x == y, x != y, x < y, x > y, x <= y, x >= y]
            cases.append((cmp_file.name, [a, b], sum(int(f) << i for i, f in enumerate(flags))))
    mixed = fixture("mixed", """kernel def main(x: F64, n: U32, ok: Bool): F64
  y = as_double(bits_lo(x), bits_hi(x))
  z = (n * 17 + 5) % 11
  if ok
    return sqrt(abs(-y)) / double(z + 1)
  else
    return double(word(y) / n)
  end
end
""")
    mix = build(mixed)
    for row, want in [([bits(-9.),0,1],bits(.5)), ([bits(18.75),3,0],bits(6.)),
                      ([0,0,0],None), ([0,1,2],None), ([0,1 << 32,1],None)]:
        cases.append((mix.name, row, want))
    depth = fixture("depth", """kernel def main(n: U32): F64
  if n == 0
    return 1.0f64
  else
    return main(n - 1)
  end
end
""")
    recurse = build(depth)
    cases += [(recurse.name, [63], bits(1.)), (recurse.name, [64], None)]
    zero = build(fixture("zero", "kernel def main(): F64\n  return 0.5f64\nend\n"))
    cases += [(zero.name, [], bits(.5)), (zero.name, [0], None)]
    (tmp / "cases.json").write_text(json.dumps(cases))
    if container:
        run("docker", "run", "--rm", "--pull", "never", "--network", "none",
            "-v", f"{tmp}:/work:ro", "-w", "/work", container, "python3", "-c", RUN)
    elif sys.platform == "linux" and platform.machine() == "x86_64":
        run(sys.executable, "-c", RUN)
    else:
        raise SystemExit("use --linux-container with an x86-64 capable Linux host")

    replay(tmp, lean, cases)
    with verifier(binary64=True) as review:
        def check(src, image, value, inputs, contracts=(), error=None, wasm=None):
            verdict = review(None, "main", [src], contracts, (value, inputs), elf=image, wasm=wasm)
            if error:
                if not verdict.returncode or error not in verdict.stdout or "TENET_ACCEPT" in verdict.stdout:
                    raise SystemExit(f"expected {error}, got {verdict}")
            elif verdict.returncode or verdict.stdout != f"TENET_ACCEPT direct-binary64-elf {len(contracts)}\n":
                raise SystemExit(str(verdict))
            print("synthetic" if error or src != source else "tree", src.name, image.name,
                  verdict.returncode, verdict.stdout.strip(), flush=True)

        check(source, tree, "33153", args, [law])
        wrong = fixture("false", law.read_text().replace("==", "!="))
        check(source, tree, "33153", args, [wrong], "binary64 contract false")
        check(source, tree, "33154", args, [law], "binary64 result mismatch")
        error = "binary64 ELF artifact"
        check(depth, recurse, "1", ["63"])
        check(depth, recurse, "1", ["64"], error=error)
        check(mixed, mix, "0.5", ["-9","0","1"])
        check(pred, cmp_file, "2", ["NaN","0"])
        check(*programs["max"], "-0", ["-0","0"])
        pair = ["2","2"]
        add, a = programs["add"]
        mul, m = programs["mul"]
        check(add, a, "4", pair)
        check(mul, m, "4", pair)
        check(mul, a, "4", pair, error=error)
        check(add, m, "4", pair, error=error)
        check(add, a, "4", pair, error="binary64 Wasm artifact", wasm=tmp / "tree.wasm")
        original = a.read_bytes()
        for label, index in [("entry",24), ("mask",152), ("startup",200), ("fuel",384),
                             ("arithmetic",original.index(bytes.fromhex("f2410f5807"))+3), ("padding",-1)]:
            data = bytearray(original)
            data[index] ^= 1
            bad = tmp / label
            bad.write_bytes(data)
            check(add, bad, "4", pair, error=error)
        bad = tmp / "trailing"
        bad.write_bytes(original + b"\n#eval IO.println 1\n")
        check(add, bad, "4", pair, error=error)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tenet", type=Path)
    parser.add_argument("--linux-container")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="opera-elf64-") as root:
        main(args.tenet.resolve(strict=True), Path(root), args.linux_container)
