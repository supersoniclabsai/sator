"""Check concrete kernel effects and compilation by a self-reproducing OPERA."""
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

from verify import ROOT, verifier


# Execute the trusted synthetic fixture with Node's Wasm engine. Replay
# uses the same layout in Lean, independent of the host implementation.
NODE = """
const fs = require('node:fs');
const mod = new WebAssembly.Module(fs.readFileSync("buffers.wasm"));
const {memory, main} = new WebAssembly.Instance(mod).exports;
const x = new DataView(memory.buffer);
const input = fs.readFileSync("in.bin");
new Uint8Array(memory.buffer).set(input);
const result = main(0,16,32,x.getUint32(48,true),x.getUint32(52,true)) >>> 0;
const copy = p => Buffer.from(memory.buffer,p,4+4*x.getUint32(p,true));
fs.writeFileSync("observed.bin",Buffer.concat([copy(result),copy(16),copy(32)]));
"""

BUFFERS = """kernel def sum(n: U32): U32
  if n == 0
    return 0
  else
    return n + sum(n - 1)
  end
end

kernel def main(src: Array(U32), dst: Mut(U32), log: Mut(U32), n: U32, flag: Bool): Array(U32)
  out = buffer(len(src), 17)
  for i in 0...len(src)
    dst[i] = dst[i] + src[i]
    log[i] = src[i] * n
    if flag
      out[i] = sum(n) + dst[i]
    end
  end
  return out
end
"""


def words(xs):
    return struct.pack(f"<{len(xs)}I", *xs)


def main(tenet, tmp):
    def run(*cmd, env=None):
        subprocess.run(cmd, cwd=tmp, env=env, check=True, timeout=480)

    def fixture(name, data):
        path = tmp / name
        path.write_bytes(data if isinstance(data, bytes) else data.encode("ascii"))
        return path

    def compile_node(source, path, compiler="seed.wasm", entry="main"):
        run("node", ROOT / "tools/opera.mjs", compiler, source, "--entry", entry, "-o", path)
        return tmp / path

    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not lean:
        raise SystemExit("expected Lean")
    empty = tmp / "empty"
    empty.mkdir()
    env = dict(os.environ, PATH=str(empty), SATOR_LEAN=lean, SATOR_RUSTC=str(empty / "rustc"))
    scan = ROOT / "examples/scan.sator"
    inp = fixture("scan.in", words([3,2,3,5,3,0,0,0]))
    out = fixture("scan.out", words([10,3,2,5,10]))
    run(sys.executable, ROOT / "tools/compile_sator.py", scan, "--kernel", "--replay", inp, out,
        "-o", "scan.wasm", env=env)
    print("SATOR kernel compilation and replay with empty PATH and no seed", flush=True)
    seed = tmp / "seed.wasm"
    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", seed)
    image = compile_node(scan, "node.wasm")
    if image.read_bytes() != (tmp / "scan.wasm").read_bytes():
        raise SystemExit("kernel translation differs between Lean and Node")
    run(tenet, "verify", scan, "--kernel", "--compiler-wasm", seed, "--wasm", image,
        "--replay", inp, out, env=env)

    src = fixture("buffers.sator", BUFFERS)
    buffers = compile_node(src, "buffers.wasm")
    args = [3,2,4,6,3,1,2,3,3,0,0,0,4,1]
    returned = [3,13,16,19,3,3,6,9,3,8,16,24]
    original = fixture("in.bin", words(args))
    run("node", "-e", NODE)
    observed = tmp / "observed.bin"
    if observed.read_bytes() != words(returned):
        raise SystemExit("synthetic Node result differs from expected buffer effects")
    print("synthetic Node return and mutable vectors", returned, flush=True)

    pair = "kernel def main(x: U32, y: U32): U32\n  return x {} y\nend\n"
    add = fixture("add.sator", pair.format("+"))
    sub = fixture("sub.sator", pair.format("-"))
    a = compile_node(add, "add.wasm")
    b = compile_node(sub, "sub.wasm")
    x = fixture("pair.in", words([7,0]))
    y = fixture("pair.out", words([7]))
    unit = fixture("unit.sator", """kernel def main(a: Mut(U32)): Unit
  i = 0
  while i < len(a)
    a[i] = a[i] + 1
    i = i + 1
  end
end
""")
    u = compile_node(unit, "unit.wasm")
    flag = fixture("flag.sator", "kernel def main(a: Bool): Bool\n  return !a\nend\n")
    f = compile_node(flag, "flag.wasm")
    with verifier(kernel=True) as review:
        def check(program, module, input_file, answer, error=None, compiler=None):
            p = review(None, "main", [program], [], wasm=module, replay=(input_file, answer),
                       compiler_wasm=compiler)
            if error:
                if not p.returncode or error not in p.stdout or "TENET_ACCEPT" in p.stdout:
                    raise SystemExit(f"expected {error}, got {p}")
            elif p.returncode or p.stdout != f"TENET_ACCEPT kernel-replay {program.read_text().count('kernel def ')}\n":
                raise SystemExit(str(p))
            print("synthetic", program.name, module.name, input_file.name, answer.name,
                  p.returncode, p.stdout.strip(), flush=True)

        check(src, buffers, original, observed)
        effects = "kernel result or mutable vector mismatch"
        trap = "invalid kernel frame, trap or replay limit exceeded"
        for i in [0,2,4,7,10]:
            wrong = returned.copy()
            wrong[i] ^= 1
            check(src, buffers, original, fixture(f"wrong-{i}", words(wrong)), effects)
        check(src, buffers, original, fixture("omitted", words(returned[:8])), effects)
        check(src, buffers, original, fixture("payload", observed.read_bytes()+b"#eval 1"), effects)
        check(src, buffers, fixture("malformed", original.read_bytes()[:-1]), observed, trap)
        check(src, buffers, fixture("trailing", words([*args,0])), observed, trap)
        check(src, buffers, fixture("short", words([0xffffffff,*args[1:]])), observed, trap)
        check(src, buffers, fixture("too-deep", words(args[:-2]+[513,1])), observed, trap)
        check(src, buffers, fixture("not-bool", words(args[:-1]+[2])), observed, trap)
        check(src, buffers, fixture("changed-input", words(args[:-1]+[0])), observed, effects)
        check(src, buffers, fixture("empty-arrays", words([0,0,0,4,1])), fixture("empty-result", words([0,0,0])))
        check(unit, u, fixture("unit-in", words([2,0xffffffff,0])), fixture("unit-out", words([2,0,1])))
        check(flag, f, fixture("false", words([0])), fixture("true", words([1])))
        check(add, a, x, y)
        check(sub, b, x, y)
        check(add, b, x, y, "kernel Wasm artifact mismatch")
        check(sub, a, x, y, "kernel Wasm artifact mismatch")
        check(add, a, x, y, "compiler replay failed", compiler=fixture("damaged.wasm", seed.read_bytes()+b"\x00"))

    # Synthetic compiler bug in a separate reviewer checkout. Change exactly
    # one byte on this small input, leaving compilation of the compiler
    # itself untouched. Both client kernels below return 7 on (7,0).
    left, right = a.read_bytes(), b.read_bytes()
    diff = [i for i,(v,w) in enumerate(zip(left,right)) if v != w]
    if len(left) != len(right) or len(diff) != 1 or (left[diff[0]], right[diff[0]]) != (0x6a,0x6b):
        raise SystemExit("expected just one add/sub opcode difference")
    for folder in ("opera","tools","verifier","proof"):
        (tmp / folder).mkdir()
    for name in ("lean-toolchain","tools/verify.py","verifier/KernelMain.lean"):
        shutil.copyfile(ROOT / name, tmp / name)
    for path in (ROOT / "proof").glob("*.lean"):
        shutil.copyfile(path, tmp / "proof" / path.name)
    compiler = (ROOT / "opera/compiler.sator").read_text()
    head, marker, tail = compiler.rpartition("  return result\n")
    if not marker:
        raise SystemExit("cannot inject synthetic compiler defect")
    n = len(add.read_bytes()) + len("main") + 1
    defect = f"  if len(input) == {n}\n    result[{diff[0]}] = 0x6b\n  end\n"
    alt = fixture("opera/compiler.sator", head+defect+marker+tail)
    altered = compile_node(alt, "altered.wasm", entry="compile")
    again = compile_node(alt, "again.wasm", compiler=altered, entry="compile")
    wrong = compile_node(add, "wrong.wasm", compiler=altered)
    if altered.read_bytes() != again.read_bytes() or wrong.read_bytes() != right:
        raise SystemExit("synthetic compiler did not reproduce itself or produce the wrong client")
    print("synthetic self-reproducing compiler emitted the valid subtraction Wasm for addition", flush=True)
    p = subprocess.run([sys.executable,"tools/verify.py",add,"--kernel","--compiler-wasm",altered,
                        "--wasm",a,"--replay",x,y], cwd=tmp, env=env, text=True, capture_output=True, timeout=480)
    if not p.returncode or "compiler produced a different kernel Wasm" not in p.stderr or "TENET_ACCEPT" in p.stdout:
        raise SystemExit(f"unexpected synthetic compiler verdict {p}")
    print("synthetic compiler mismatch", p.returncode, p.stderr.strip(), flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="sator-kernel-replay-") as folder:
        main(Path(sys.argv[1]).resolve(strict=True), Path(folder))
