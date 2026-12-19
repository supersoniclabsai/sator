"""Compare standalone recursive GPU programs with the FIFO reducer and Python."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

MASK = (1 << 32) - 1
NODES = 65536
STEPS = 1 << 26

FIB = """net def main(n : U32) : U32
  if n < 2
    n
  else
    main(n - 1) + main(n - 2)
  end
end
"""
MIX = """net def main(depth : U32, seed : U32) : U32
  if depth == 0
    seed ^ (seed * 3266489917 + 21342413)
  else
    left = main(depth - 1, seed * 1664525 + 1013904223)
    right = main(depth - 1, seed * 22695477 + 1)
    (left - right * 17) ^ (seed * 16374431)
  end
end
"""
TRI = """net def main(n : U32, s : U32) : U32
  if n == 0
    s
  else
    a = main(n - 1, s * 3 + 1)
    b = main(n - 1, s * 5 + 2)
    c = main(n - 1, s * 7 + 3)
    ((a - b) * 19) ^ c
  end
end
"""
GUARD = """net def main(stop : Bool, n : U32) : U32
  if stop
    n
  else
    main(false, n + 1) + main(false, n + 2)
  end
end
"""
PARITY = """net def main(n : U32) : Bool
  if n < 2
    n == 1
  else
    main(n - 1) != main(n - 2)
  end
end
"""
CHAIN = """net def main(n : U32) : U32
  bump(bump(n))
end
net def bump(n : U32) : U32
  n + 1
end
"""
HIGHER = CHAIN.replace("bump(bump(n))", "f = ->bump()\n  f.call(n)")


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, (a + b) & MASK
    return a


def mix(n, s):
    if n == 0:
        return (s ^ (3266489917 * s + 21342413)) & MASK
    a = mix(n - 1, (1664525 * s + 1013904223) & MASK)
    b = mix(n - 1, (22695477 * s + 1) & MASK)
    return ((a - 17 * b) ^ (16374431 * s)) & MASK


def tri(n, s):
    if n == 0:
        return s
    a, b, c = [tri(n - 1, (m * s + k) & MASK) for m, k in [(3, 1), (5, 2), (7, 3)]]
    return (((a - b) * 19) ^ c) & MASK


def run(cmd, *, cwd=None, error=None):
    env = dict(os.environ, ROTAS_NET_GPU_STATS="1")
    proc = subprocess.run(list(map(str, cmd)), env=env, cwd=cwd, capture_output=True, timeout=120)
    if error:
        if proc.returncode <= 0 or proc.stdout or error.encode() not in proc.stderr:
            raise AssertionError((error, proc))
    elif proc.returncode:
        raise AssertionError(proc)
    return proc


def build(root, options, name, source, *, nodes=NODES, steps=STEPS):
    path = root / name
    path.mkdir()
    src = path / "input.sator"
    src.write_text(source, encoding="utf-8")
    (path / "sator.sator").write_text(
        'build do\n  name "net"\n  source "input.sator"\n  target :cuda\n'
        f'  gpu :{options.arch}\n  nodes {nodes}\n  steps {steps}\n'
        '  emit :ptx, :cubin, :binary\nend\n', encoding="utf-8")
    run([options.compiler, "build"], cwd=path)
    exe = path / "build" / ("net.exe" if os.name == "nt" else "net")
    image = exe.with_suffix(".cubin").read_bytes()
    ptx = exe.with_suffix(".ptx").read_text(encoding="utf-8")
    if not image.startswith(b"\x7fELF") or image not in exe.read_bytes():
        raise AssertionError(f"missing embedded image in {exe}")
    for entry in ["st_net_open", "st_net_walk", "st_net_join"]:
        if f".entry {entry}(" not in ptx:
            raise AssertionError(f"missing {entry}")
    return exe


def graph(compiler, src, args):
    p = run([compiler, "run", src, "--stats", "--steps", STEPS, "--nodes", NODES, "--", *args])
    stats = dict(re.findall(rb"(\w+): (\d+)", p.stderr))
    return int(p.stdout), int(stats[b"calls"]), int(stats[b"interactions"])


def device(exe, args, answer, *, parallel=False, tool=None):
    cmd = [exe, *args]
    if tool:
        log = exe.parent / (tool + ".log")
        cmd = ["compute-sanitizer", "--tool", tool, "--error-exitcode=9", "--log-file", log, *cmd]
    p = run(cmd)
    if p.stdout != f"{answer}\n".encode():
        raise AssertionError((answer, p))
    if tool and "0 errors" not in log.read_text():
        raise AssertionError(log.read_text())
    s = {key: int(value) for key, value in re.findall(r"(\w+)=(\d+)", p.stderr.decode())}
    if parallel and not (s["frontier"] >= s["warp_active"] > 1 and s["sms_at_least"] > 0):
        raise AssertionError(("no parallel traversal observed", p))
    return s


def check(root, options):
    cases = [
        ("fib", FIB, fib, [(0,), (1,), (2,), (13,), (17,)], (22,)),
        ("mix", MIX, mix, [(0, MASK), (1, 0), (8, 42)], (13, MASK)),
        ("tri", TRI, tri, [(1, 2), (5, MASK)], (8, 42)),
        ("parity", PARITY, lambda n: fib(n) & 1, [(0,), (1,), (10,)], (18,)),
    ]
    for name, source, oracle, small, large in cases:
        exe = build(root, options, name, source)
        for args in small:
            expected = oracle(*args)
            ref = graph(options.compiler, root / name / "input.sator", args)
            stats = device(exe, args, expected)
            if ref != (expected, stats["calls"], stats["steps"]):
                raise AssertionError((name, args, ref, stats))
        expected = oracle(*large)
        counts = set()
        for _ in range(3):
            stats = device(exe, large, expected, parallel=True)
            counts.add((stats["calls"], stats["steps"]))
        if len(counts) != 1:
            raise AssertionError((name, large, counts))
        print(name, large, expected, stats, flush=True)
        if options.sanitize and name in {"fib", "mix"}:
            for mode in ["memcheck", "initcheck"]:
                device(exe, large, expected, parallel=True, tool=mode)
                print(name, mode, "passed", flush=True)

    ticks = graph(options.compiler, root / "fib/input.sator", (13,))[2]
    exact = build(root, options, "exact", FIB, steps=ticks)
    device(exact, (13,), fib(13))
    short = build(root, options, "short", FIB, steps=ticks - 1)
    run([short, 13], error="interaction limit")
    tiny = build(root, options, "tiny", MIX, nodes=35)
    run([tiny, 4, 1], error="node limit")
    guard = build(root, options, "guard", GUARD, steps=1024)
    device(guard, (1, MASK), MASK)
    run([guard, 0, 4], error="interaction limit")
    run([guard, 2, 1], error="Bool")
    run([guard, 1, MASK + 1], error="unsigned")
    for source, error in [(CHAIN, "depends on"), (HIGHER, "first-order")]:
        src = root / "invalid.sator"
        src.write_text(source, encoding="utf-8")
        run([options.compiler, "ptx", src], error=error)
    print("FIFO counts, ordered joins, guards, budgets and rejected programs passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--arch", default="sm_75")
    parser.add_argument("--sanitize", action="store_true")
    options = parser.parse_args()
    if not re.fullmatch(r"sm_[0-9]{2,3}", options.arch):
        parser.error("expected a GPU architecture such as sm_75")
    options.compiler = options.compiler.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="sator-net-") as tmp:
        check(Path(tmp), options)


if __name__ == "__main__":
    main()
