"""Link native SATOR objects to independent callers and exercise the local C ABI."""
import argparse
import os
from pathlib import Path
import platform
import re
import random
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TESTS = ROOT / "tests/native"
TARGETS = {("Linux", "x86_64"): "linux-x64", ("Windows", "amd64"): "windows-x64",
           ("Darwin", "arm64"): "macos-arm64"}
CASES = {TESTS / "share.sator": ["rotate", "shared", "masks"],
         ROOT / "examples/adder/ripple.sator": ["ripple"],
         TESTS / "abi.sator": ["identity", "mix", "wide"],
         ROOT / "tests/support/registers.sator": ["spill", "positions", "predicate", "swapped", "short", "choices"]}


def run(*args, **options):
    subprocess.run(args, timeout=120, check=True, **options)


def reassemble(obj, entry):
    """Round-trip the instructions independently of OPERA's Mach-O writer."""
    def code(path):
        dump = subprocess.check_output(["otool", "-s", "__TEXT", "__text", path], timeout=30)
        return b"".join(word for row in dump.splitlines()[2:] for word in row.split()[1:])

    dump = subprocess.check_output(["otool", "-tvV", obj], text=True, timeout=30)
    body = re.findall(r"^[0-9a-fA-F]{16}\s+(.+)$", dump, re.M)
    asm, other = obj.with_suffix(".s"), obj.with_suffix(".rebuilt.o")
    asm.write_text(f".text\n.globl _st_{entry}\n.p2align 2\n_st_{entry}:\n" + "\n".join(body) + "\n")
    run("clang", "-arch", "arm64", "-c", asm, "-o", other)
    original = code(obj)
    if not body or not original or original != code(other):
        raise AssertionError(f"ARM64 assembly did not reproduce the text section of {obj}")
    return len(body)


def random_expression(rng, args):
    """Generate a typed straight-line DAG and the same C unsigned operations."""
    values = [f"a{i}" for i in range(args)]
    lines, c = [], []
    for i in range(40):
        a = rng.choice(values)
        b = rng.choice(values)
        op = rng.choice(["+", "-", "*", "^", "&", "|", "<<", ">>", "if"])
        if op == "if":
            x, y = rng.sample(values, 2)
            comp = rng.choice(["==", "!=", "<", ">", "<=", ">="])
            source = f"if {x} {comp} {y}\n    {a}\n  else\n    {b}\n  end"
            expr = f"{x} {comp} {y} ? {a} : {b}"
        else:
            if op in ("<<", ">>"):
                b = str(rng.randrange(1, 32))
            elif rng.randrange(3) == 0:
                b = str(rng.choice([0, 1, 3, 4, 127, 255, 65535, 4294967295, rng.getrandbits(32)]))
            source = f"{a} {op} {b}"
            expr = source + ("u" if b.isdigit() else "")
        lines.append(f"  t{i} = {source}")
        c.append(f"  uint32_t t{i} = {expr};")
        values.append(f"t{i}")
    # Force a wide live set. The two-operand instructions before the
    # reduction also exercise delayed conditions, spills and reloads.
    rng.shuffle(values)
    tail = " + ".join(values)
    return "\n".join(lines + ["  " + tail]), "\n".join(c + [f"  return {tail};"])


def fixtures(count):
    yield "ripple", 3, (ROOT / "examples/adder/ripple.sator").read_text(), (
        "  return (a0 & 15) + (a1 & 15) + (a2 & 1);")
    yield "flags", 9, """def flags(a:Bool,b:U32,c:U32,d:U32,e:Bool,f:U32,g:U32,h:Bool,i:U32):U32
  if a ^ e ^ h
    b * c + d * f
  else
    g - i
  end
end
""", "  return (!!a0 ^ !!a4 ^ !!a7) ? a1 * a2 + a3 * a5 : a6 - a8;"
    yield "rotate", 1, """def rotate(x:U32):U32
  (x << 7) | (x >> 25)
end
""", "  return (a0 << 7) | (a0 >> 25);"
    yield "scaled", 3, """def scaled(x:U32,y:U32,z:U32):U32
  a = x * 4 + y
  b = x * 17 - x * 12
  c = z * 7 + y * 7
  (a ^ b) + c
end
""", "  return ((a0 * 4 + a1) ^ (a0 * 5)) + 7 * (a2 + a1);"
    for name, factor in [("small", 0), ("medium", 503), ("wide", 70001)]:
        # Both high and low input bits matter. Vary the result width.
        yield name, 2, f"""def {name}(x:U32,y:U32):U32
  a = (x >> 27) & 15
  b = y & 7
  p = a * a + b * b
  q = (a ^ b) * (a + b)
  r = (p * q + a * 123) ^ (p + b * 31)
  ((r + p * 2 + b * q + 1) & 255) + a * {factor}
end
""", f"""
  uint32_t a = (a0 >> 27) & 15, b = a1 & 7;
  uint32_t p = a*a + b*b, q = (a^b) * (a+b);
  uint32_t r = (p*q + a*123) ^ (p + b*31);
  return ((r + p*2 + b*q + 1) & 255) + a * {factor};"""
    rng = random.Random(271828)
    for i in range(count):
        n = [2, 3, 4, 5, 6, 7, 12][i % 7]
        args = ",".join(f"a{j}:U32" for j in range(n))
        body, c = random_expression(rng, n)
        yield f"case{i}", n, f"def case{i}({args}):U32\n{body}\nend\n", c


def differential(opera, tmp, count, level, target):
    files = []
    c = ["#include <stdint.h>", "#include <stdio.h>"]
    main = ["int main(void) { uint32_t s = 0;",
           "for (int i=0; i<8192; ++i) { uint32_t x[12];",
           "for (int j=0; j<12; ++j) { s = s*1664525u + 1013904223u;",
           "x[j] = i == 0 ? 0 : i == 1 ? UINT32_MAX : i == 2 ? 0x80000000u : s; }",
           "if (i < 512) { x[0] = i & 15; x[1] = (i >> 4) & 15; x[2] = i >> 8; }"]
    for name, n, source, oracle in fixtures(count):
        path = tmp / (name + ".sator")
        path.write_text(source, encoding="ascii")
        obj = tmp / f"{name}-{level}.o"
        run(opera, "obj", path, "--entry", name, "--target", target, f"-O{level}", "-o", obj)
        files.append(obj)
        args = ", ".join(f"uint32_t a{j}" for j in range(n))
        params = ", ".join(f"x[{j}]" for j in range(n))
        c.append(f"extern uint32_t st_{name}({args});")
        c.append(f"static uint32_t ref_{name}({args}) {{\n{oracle}\n}}")
        main.append(f"{{ uint32_t got = st_{name}({params}), want = ref_{name}({params});")
        main.append(f'if (got != want) {{ fprintf(stderr, "{name} trial %d got %u want %u\\n", i, got, want); return 1; }} }}')
    main.append("} return 0; }")
    driver = tmp / "test.c"
    driver.write_text("\n".join(c + main), encoding="ascii")
    exe = tmp / f"test-{level}.exe"
    run(os.environ.get("CC", "gcc" if os.name == "nt" else "cc"), "-std=c11", "-O2", driver, *files, "-o", exe)
    run(exe)
    print(f"-O{level} matched {8192*len(files):,} independent results across {len(files)} objects", flush=True)


def check_objects(opera, tmp, target, count=28):
    apple = target == "macos-arm64"
    instructions = 0
    cc = os.environ.get("CC", "gcc" if target == "windows-x64" else "cc")
    cache = os.environ.get("SWIFT_MODULECACHE_PATH", str(tmp/"modules"))
    random_dir = tmp / "differential"
    random_dir.mkdir()
    for level in range(4):
        if count >= 0:
            differential(opera, random_dir, count, level, target)
        files = []
        for source, entries in CASES.items():
            for entry in entries:
                obj = tmp / f"{entry}{level}.o"
                run(opera, "obj", source, "--entry", entry, "--target", target, f"-O{level}", "-o", obj)
                files.append(obj)
                if apple:
                    instructions += reassemble(obj, entry)
        binary = tmp / f"call{level}.exe"
        run(cc, "-Wall", "-Wextra", "-Werror", "-O2", TESTS/"caller.c", *files, "-o", binary)
        run(binary)
        if apple:
            swift = tmp / f"abi{level}"
            run("swiftc", "-warnings-as-errors", "-module-cache-path", cache,
                TESTS/"caller.swift", *files, "-o", swift)
            run(swift)
    if apple:
        print(instructions, "ARM64 instructions reassembled byte for byte", flush=True)
    print(target, "object ABI passed at all four levels", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("opera", type=Path, help="native OPERA executable")
    parser.add_argument("--cases", type=int, default=28)
    args = parser.parse_args()
    target = TARGETS.get((platform.system(), platform.machine().lower()))
    if not target:
        parser.error("requires Linux x86-64, Windows x64 or macOS arm64")
    with tempfile.TemporaryDirectory() as folder:
        check_objects(args.opera.resolve(), Path(folder), target, args.cases)


if __name__ == "__main__":
    main()
