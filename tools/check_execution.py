"""Exercise exact independently accepted ripple-adder bundles on Linux x86-64.

For another host, --linux-container IMAGE uses a local Python 3 image with
x86-64 execution support and a Zig cross-linker. No GPU device is required.
Only run this on a trusted build machine with the repository example.
"""
import argparse
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

from check_ice40 import BENCH, WASM
from verify import ROOT, verifier

HARNESS = r"""
#include <stdint.h>
#include <stdio.h>
extern uint32_t st_ripple(uint32_t, uint32_t, uint32_t);
int main(void) {
  for (unsigned i = 0; i < 512; ++i) {
    unsigned x = i >> 5, y = (i >> 1) & 15, carry = i & 1;
    if (st_ripple(x, y, carry) != x + y + carry) return 1;
  }
  puts("512/512");
}
"""

LINUX = r"""
import subprocess
for i in range(512):
    x, y, c = i >> 5, i >> 1 & 15, i & 1
    out = subprocess.check_output(["./adder", str(x), str(y), str(c)], timeout=10)
    if out != f"{x+y+c}\n".encode():
        raise SystemExit(f"ELF mismatch at {i}: {out!r}")
print("Linux executable 512/512")
if subprocess.check_output(["./linked"], timeout=10) != b"512/512\n":
    raise SystemExit("unexpected object harness result")
print("Linux object 512/512")
"""


def exercise(bundle, work, image):
    def run(*cmd):
        return subprocess.check_output(cmd, cwd=work, timeout=240, text=True)

    (work / "runner.c").write_text(HARNESS, encoding="ascii")
    run("cc", "-O2", "-std=c11", "runner.c", bundle / "module.c", "-o", "host")
    if run("./host") != "512/512\n":
        raise SystemExit("unexpected C harness result")
    print("Host C 512/512", flush=True)
    print(run("node", "-e", WASM, bundle / "module.wasm").strip(), flush=True)
    (work / "tb.v").write_text(BENCH, encoding="ascii")
    run("iverilog", "-g2012", "-s", "adder_tb", "-o", "sim", "tb.v", bundle / "module.v")
    if "512/512" not in run("vvp", "sim").splitlines():
        raise SystemExit("RTL simulation did not finish")
    print("RTL simulation 512/512", flush=True)

    # Copy to change permissions without changing any evidence file.
    program = work / "adder"
    shutil.copyfile(bundle / "linux.elf", program)
    program.chmod(0o700)
    if image:
        run("zig", "cc", "-target", "x86_64-linux-musl", "-static", "-O2",
            "runner.c", bundle / "linux.o", "-o", "linked")
        print(run("docker", "run", "--rm", "--network", "none", "--pull", "never",
                  "-v", f"{work}:/work:ro", "-w", "/work", image, "python3", "-c", LINUX))
    else:
        run("cc", "-O2", "runner.c", bundle / "linux.o", "-o", "linked")
        print(run(sys.executable, "-c", LINUX))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tenet", type=Path)
    parser.add_argument("--linux-container")
    args = parser.parse_args()
    if not args.linux_container and (sys.platform != "linux" or platform.machine() != "x86_64"):
        parser.error("use Linux x86-64 or --linux-container IMAGE")
    tenet = args.tenet.resolve(strict=True)
    src = ROOT / "examples/adder/ripple.sator"
    spec = ROOT / "examples/adder/spec.sator"
    with tempfile.TemporaryDirectory(prefix="sator-execute-") as tmp, verifier() as verify:
        for plan, flags in [("registers", []), ("stack", ["--no-opt"])]:
            work = Path(tmp, plan).resolve()
            work.mkdir()
            bundle = work / "evidence"
            subprocess.run([tenet, "evidence", src, "--contract", spec, "--entry",
                            "ripple", *flags, "-o", bundle], check=True)
            result = verify(bundle, "ripple", [src], [spec])
            if result.returncode or result.stdout != "TENET_ACCEPT scalar 1\n":
                raise SystemExit(result.stdout or "no verdict")
            if (bundle / "proof").read_bytes().split()[0] != plan.encode():
                raise SystemExit("unexpected allocation plan")
            print(plan, result.stdout.strip(), flush=True)
            exercise(bundle, work, args.linux_container)


if __name__ == "__main__":
    main()
