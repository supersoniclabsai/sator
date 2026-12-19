"""Review the SATOR ELF writer and execute only checked, trusted fixtures."""
import argparse
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

from check_ice40 import WASM
from verify import ROOT, verifier

# Synthetic scalar program covering unsigned comparisons, wraparound, shifts
# and both paths through select. Use all six predicates independently.
OPS = ["==", "!=", "<", "<=", ">", ">="]
ARITH = "def main(x: U32, y: U32, b: Bool): U32\n" + "".join(
    f"  c{i} = if x {op} y\n    {1 << i}\n  else\n    0\n  end\n"
    for i, op in enumerate(OPS)
) + """  flags = c0 | c1 | c2 | c3 | c4 | c5
  if b
    (x * 7 - y) ^ (flags << 24)
  else
    ((y + x) & 4294967232) | flags
  end
end
"""

RUN = r"""
import platform, subprocess
print("Linux host", platform.machine())
def check(path, args, expected):
    p = subprocess.run(["./" + path, *map(str, args)], capture_output=True, timeout=10)
    code = 2 if expected is None else 0
    data = b"" if expected is None else f"{expected}\n".encode()
    if (p.returncode, p.stdout, p.stderr) != (code, data, b""):
        raise SystemExit((path, args, p.returncode, p.stdout, p.stderr, expected))
for x in range(16):
    for y in range(16):
        for c in range(2):
            check("adder", [x,y,c], x+y+c)
print("synthetic adder inputs 512/512")
xs = [0,1,2147483647,2147483648,4294967295]
for x in xs:
    for y in xs:
        flags = sum(int(b)<<i for i,b in enumerate([x==y,x!=y,x<y,x<=y,x>y,x>=y]))
        check("arith",[x,y,0], ((y+x)&4294967232)|flags)
        check("arith",[x,y,1], ((x*7-y)^(flags<<24))&4294967295)
print("synthetic boundary inputs 50/50")
for args in [[],[0,0],[0,0,0,0],[0,0,2],["",0,1],["1x",0,0],[-1,0,1],[0,4294967296,1]]:
    check("arith", args, None)
print("synthetic invalid invocations 8/8")
"""


def faulty_writer(tmp, env):
    # Synthetic compiler bug in a private source-only checkout. Keep the
    # reader, linked input, checked law and verifier intact.
    for name in ["lean-toolchain", "tools/compile_sator.py", "tools/verify.py",
                 "verifier/CompileMain.lean", "verifier/Main.lean",
                 "opera/compiler.sator", "opera/scalar.sator", "opera/linux.sator",
                 "examples/linked/main.sator", "examples/linked/spec.sator"]:
        (tmp / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, tmp / name)
    (tmp / "proof").mkdir()
    for source in (ROOT / "proof").glob("*.lean"):
        shutil.copyfile(source, tmp / "proof" / source.name)
    writer = tmp / "opera/linux.sator"
    original = writer.read_text()
    mutant = original.replace("select(tag == 3, 3, 0x2b)", "select(tag == 3, 0x2b, 3)")
    if mutant == original:
        raise SystemExit("missing add/subtract choice in writer")
    writer.write_text(mutant)
    command = [sys.executable, "tools/compile_sator.py", "examples/linked/main.sator",
               "--contract", "examples/linked/spec.sator", "--elf", "-o", "wrong.elf"]
    result = subprocess.run(command, cwd=tmp, env=env, capture_output=True, text=True, timeout=420)
    if (not result.returncode or "expected the exact scalar Linux x86-64 stack image" not in result.stderr
            or (tmp / "wrong.elf").exists()):
        raise SystemExit(result.stderr or "faulty writer published a file")
    print("synthetic swapped add/subtract", result.returncode, result.stderr.strip(), "output absent", flush=True)


def main(tenet, tmp, image):
    def run(*cmd, env=None):
        subprocess.run(cmd, cwd=tmp, env=env, check=True, timeout=420)

    compiler = ROOT / "tools/compile_sator.py"
    adder = ROOT / "examples/adder/ripple.sator"
    spec = adder.with_name("spec.sator")
    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not lean:
        raise SystemExit("missing Lean")
    empty = tmp / "empty"
    empty.mkdir()
    env = dict(os.environ, PATH=str(empty), SATOR_LEAN=lean, SATOR_RUSTC=str(empty / "rustc"))
    run(sys.executable, compiler, adder, "--entry", "ripple", "--contract", spec,
        "--elf", "-o", "adder", env=env)
    print("compiled ELF with empty PATH", flush=True)
    faulty_writer(tmp / "mutant", env)
    run(tenet, "verify", adder, "--entry", "ripple", "--contract", spec, "--elf", "adder")
    # Bootstrap independently for the Node path and review the writer itself.
    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    host = ROOT / "tools/opera.mjs"
    writer = ROOT / "opera/linux.sator"
    run("node", host, "seed.wasm", writer, "-o", "writer.wasm")
    run(tenet, "verify", writer, "--kernel", "--entry", "compile", "--wasm", "writer.wasm")
    run("node", ROOT / "tools/check_elf_writer.mjs", "writer.wasm")
    run("node", host, "seed.wasm", adder, "--linked", "--entry", "ripple", "-o", "adder.wasm")
    run("node", host, "seed.wasm", adder, "--elf", "--entry", "ripple", "-o", "node.elf")
    run(tenet, "evidence", adder, "--entry", "ripple", "--no-opt", "-o", "rust")
    file = tmp / "adder"
    data = file.read_bytes()
    if not data == (tmp / "node.elf").read_bytes() == (tmp / "rust/linux.elf").read_bytes():
        raise SystemExit("Lean execution, Node and Rust disagree on ELF")
    print("three matching ELF images", len(data), "bytes", flush=True)

    arith = tmp / "arith.sator"
    arith.write_text(ARITH)
    run("node", host, "seed.wasm", arith, "--elf", "-o", "arith")
    with verifier() as verify:
        web = verify(None, "ripple", [adder], [spec], wasm=tmp / "adder.wasm")
        if web.returncode or web.stdout != "TENET_ACCEPT direct-wasm 1\n":
            raise SystemExit(web.stdout or "no Wasm verdict")
        print(web.stdout.strip(), flush=True)
        run("node", "-e", WASM, "adder.wasm")

        def review(path, source=adder, error=None):
            synthetic = source == arith
            p = verify(None, "main" if synthetic else "ripple", [source],
                       [] if synthetic else [spec], elf=path)
            if error:
                if not p.returncode or error not in p.stdout:
                    raise SystemExit(p.stdout or "bad artifact accepted")
                print("synthetic rejection", path.name, p.returncode, p.stdout.strip(), flush=True)
            elif p.returncode or p.stdout != f"TENET_ACCEPT direct-elf {0 if synthetic else 1}\n":
                raise SystemExit(p.stdout or "no ELF verdict")
            else:
                print(path.name, p.stdout.strip(), flush=True)
        review(tmp / "arith", arith)
        mismatch = "expected the exact scalar Linux x86-64 stack image"
        review(tmp / "arith", error=mismatch)
        for name, at in [("header", 24), ("startup", 180), ("body", 176+27+3*79), ("exit", -1)]:
            changed = bytearray(data)
            changed[at] ^= 1
            path = tmp / name
            path.write_bytes(changed)
            review(path, error=mismatch)
        (tmp / "trailing").write_bytes(data + b"\x00")
        review(tmp / "trailing", error=mismatch)
    for flags in [["--kernel"], ["--binary64"], ["--result", "0"],
                  ["--wasm", "writer.wasm"], ["--evidence", "rust"]]:
        p = subprocess.run([tenet, "verify", adder, "--elf", file, *flags],
                           cwd=tmp, capture_output=True, text=True, timeout=60)
        if not p.returncode or "--elf requires only scalar" not in p.stderr:
            raise SystemExit(p.stderr or "accepted incompatible ELF options")
    print("5 synthetic incompatible requests rejected", flush=True)
    (tmp / "arith").chmod(0o700)
    if image:
        run("docker", "run", "--rm", "--pull", "never", "--network", "none",
            "-v", f"{tmp}:/work:ro", "-w", "/work", image, "python3", "-c", RUN)
    elif sys.platform == "linux" and platform.machine() == "x86_64":
        run(sys.executable, "-c", RUN)
    else:
        raise SystemExit("use --linux-container with an x86-64 capable Linux host")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tenet", type=Path)
    parser.add_argument("--linux-container")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        main(args.tenet.resolve(), Path(work), args.linux_container)
