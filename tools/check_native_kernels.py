"""Run the same integer kernel cases through OPERA, Wasm, PTX and RTL."""
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ARRAYS = ROOT / "tests/native/arrays.sator"
FILES = ROOT / "tests/native/files.sator"
RECURSIVE = ROOT / "examples/recursive_sum.sator"
DEVICE = ROOT / "tests/native/device.sator"
MASK = (1 << 32) - 1


def integer_cases():
    def nested(a, b, c):
        if c:
            return ((a << (b & 31)) ^ (b >> (a & 31))) & MASK
        return 0 if a == b else ((a*b) & MASK) // ((a-b) & MASK)
    pairs = [(0, 0), (1, 33), (32, 32), (2**31, 65), (MASK, MASK-1), (123, 17)]
    yield DEVICE, "nested", [([x, y, c], nested(x, y, c)) for x, y in pairs for c in (0, 1)] + [
        ([123, 456, 2], None)]
    yield ARRAYS, "main", [([n, x], sum(7+i*x+i*(i-1)//2 for i in range(n)) & MASK)
                           for n, x in [(0, 0), (1, 1), (7, 9), (14, MASK-2)]]
    yield ARRAYS, "lazy", [([n], 31+32 % n if n else 17) for n in (0, 1, 5, 32, 33)]
    yield ARRAYS, "index", [([0], 42), ([1], 42), ([2], None), ([MASK], None)]
    yield ARRAYS, "divide", [([0], None), ([2], 42), ([42], 2)]
    yield RECURSIVE, "total", [([1, n+1, x], (n*(n+1)//2*x) & MASK)
                               for n, x in [(1, 0), (2, 3), (15, MASK), (100, 2)]]


def check_rtl(path, entry, cases):
    text = path.read_text()
    if not text.endswith((ROOT / "opera/runtime/kernel.v").read_text()):
        raise AssertionError("incomplete kernel RTL")
    # Only live descriptors and instructions are allowed as destinations.
    rom = {}
    for address, opcode, operand in re.findall(r"15'd(\d+): ins=40'h(..)(.{8});", text):
        pc = int(address)
        if pc in rom:
            raise AssertionError(f"duplicate ROM address {pc}")
        rom[pc] = int(opcode, 16), int(operand, 16)
    root = int(re.search(r"localparam ENTRY=(\d+);", text)[1])
    if rom[root][0] != 0xf0 or rom[root][1] >> 25 != len(cases[0][0]):
        raise AssertionError("entry descriptor")
    for op, arg in rom.values():
        if op in (4, 5, 12, 13) and arg not in rom:
            raise AssertionError("branch outside the ROM")
        if op == 0x10 and arg >= 2 and rom[arg-2][0] != 0xf0:
            raise AssertionError("missing callee descriptor")
        if op == 0xf0 and (arg & 0x7fff) not in rom:
            raise AssertionError("missing method body")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        return
    tb = path.with_suffix(".tb.v")
    lines = [
        "module tb;",
        "reg clk=0, reset=1, start=0;",
        "always #1 clk=~clk;",
        "reg [31:0] args [0:63];",
        "wire [5:0] idx;",
        "wire done, trap;",
        "wire [31:0] result;",
        f"st_{entry} dut(clk,reset,start,args[idx],idx,done,trap,result);",
        "initial begin #2000000; $fatal(1); end",
        "initial begin @(negedge clk); reset=0;",
    ]
    for args, expected in cases:
        lines.extend(f"args[{i}]=32'h{x:08x};" for i, x in enumerate(args))
        lines.append("start=1; @(negedge clk); start=0; while (!done) @(negedge clk);")
        if expected is None:
            lines.append("if (trap!==1) $fatal(1);")
        else:
            lines.append(f"if (trap!==0 || result!==32'h{expected:08x}) $fatal(1);")
    tb.write_text("\n".join([*lines, "$finish; end", "endmodule", ""]))
    executable = path.with_suffix(".vvp")
    subprocess.run(["iverilog", "-g2012", "-s", "tb", "-o", executable, path, tb],
                   check=True, timeout=60)
    subprocess.run(["vvp", executable], check=True, timeout=60)


def kernel_checks(opera, build, modules):
    from check_native_ptx import check_ptx
    count = 0
    for source, entry, tests in integer_cases():
        for args, expected in tests:
            cmd = [opera, "run", source, "--entry", entry, "--", *map(str, args)]
            run = subprocess.run(cmd, capture_output=True, timeout=15)
            if expected is None:
                if run.returncode <= 0 or run.stdout:
                    raise AssertionError((cmd, run))
            elif run.returncode != 0 or run.stdout != f"{expected}\n".encode():
                raise AssertionError((cmd, expected, run))
        for level in range(4):
            wasm = build(source, entry, "wasm", level)
            modules.append(dict(name=entry, bytes=list(wasm.read_bytes()), tests=tests))
            ptx = build(source, entry, "ptx", level)
            rtl = build(source, entry, "verilog", level)
            if shutil.which("ptxas"):
                subprocess.run(["ptxas", "-arch=sm_75", ptx, "-o", ptx.with_suffix(".cubin")],
                               check=True, timeout=60)
            check_ptx(ptx, entry, tests)
            check_rtl(rtl, entry, tests)
            count += len(tests)
    for target in ("ptx", "verilog"):
        path = rtl.parent / f"bad-array.{target}"
        result = subprocess.run([opera, "build", FILES, "--entry", "length", "--target", target,
                                 "-o", path], capture_output=True, timeout=15)
        if result.returncode <= 0 or path.exists():
            raise AssertionError("device entry cannot accept array file arguments")
    simulated = shutil.which("iverilog") and shutil.which("vvp")
    print(count, "integer cases across all levels, PTX model and RTL",
          "simulation" if simulated else "ROM checks", flush=True)
