"""Cross-check standalone GPU workers, actual machine images and failure exits."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

FLOW = """kernel def first(i:U32, delta:U32):U32
  return i * 2654435761 + delta
end
kernel def step(i:U32, data:Array(U32)):U32
  return (data[i] + 7) ^ (i >> 39)
end
kernel def main():U32
  n = 4097
  x = par_map(n,first,19)
  for k in 0...4
    y = par_map(n,step,x)
    swap(y,x)
  end
  return par_sum(n,step,x) ^ par_sum(4096,step,x) ^ par_sum(4095,step,x) ^ par_sum(0,step,x)
end
"""
PACK = """kernel def make(i:U32):Tuple(U32,Tuple(F32,U32))
  return pack(i*3,pack(as_float(i * 2654435761),i+5))
end
kernel def test(i:U32, v:Array(Tuple(U32,Tuple(F32,U32))), y:Tuple(U32,F32)):U32
  a = v[i]
  b = pack(a.0,a.1.1)
  b = pack(b.1,b.0)
  return b.0 + b.1 * y.0 + bits(a.1.0) + bits(y.1)
end
kernel def main():U32
  x = par_map(129,make)
  h = par_sum(129,test,x,pack(4,-0.0))
  return h ^ par_sum(9,test,x,pack(0,3.25))
end
"""
PRIVATE = """kernel def bump(v:Mut(U32), i:U32):U32
  v[i] = v[i] + 7
  return v[i]
end
kernel def make(i:U32):Array(U32)
  v = buffer(7,i)
  none = buffer(0,bump(v,1))
  for k in 0...len(v)
    if k == 1
      continue
    end
    v[k] = v[k] + k + len(none)
  end
  return v
end
kernel def sumrow(i:U32,x:Array(Array(U32))):U32
  j = 0
  total = 0
  while true
    if j >= len(x[i])
      break
    end
    total = total * 33 + x[i][j]
    j = j + 1
  end
  return select(i < len(x),total,42 / (i-i))
end
kernel def main():U32
  v = par_map(193,make)
  return par_sum(193,sumrow,v)
end
"""
LARGE = """kernel def work(i:U32):U32
  x = buffer(8193, 10)
  y = buffer(3, i)
  x[8192] = i * 7
  swap(x,y)
  return x[i%3] + y[8192] + len(x) + len(y)
end
kernel def main():U32
  return par_sum(7,work)
end
"""
EDGE = """kernel def work(i:U32, edges:Array(U32)):U32
  x = as_float(edges[i % len(edges)])
  y = as_float(edges[(i / len(edges)) % len(edges)])
  z = bits(max(x,y)) ^ bits(min(y,x))
  p = bits(sqrt(abs(x))) + bits(x * y + x)
  q = bits(y / x) + word(x) + bits(float(word(y)))
  return z * (i+1) + p * 37 + q * 11 + select(x!=y,7,3)
end
kernel def main():U32
  v = buffer(16,0)
  v[1] = 0x80000000
  v[2] = 1
  v[3] = 0x80000001
  v[4] = 0x7fffff
  v[5] = 0x7f800000
  v[6] = 0xff800000
  v[7] = 0x7f800001
  v[8] = 0x7fc12345
  v[9] = 0xffffffff
  v[10] = 0x3f800000
  v[11] = 0xbf800000
  v[12] = 0x7f7fffff
  v[13] = 0x4f800000
  v[14] = 0x4f7fffff
  v[15] = 0x00800000
  return par_sum(256,work,v)
end
"""
SAFETY = """kernel def work(i:U32):U32
  a = buffer(128, i)
  if i == 128
    return a[i]
  end
  return a[0]
end
kernel def main():U32
  return par_sum(129,work)
end
"""
COUNTERS = """kernel def work(i:U32):U32
  a = buffer(131, 4294967295)
  for j in 0...17
    k = (i + j) & 7
    a[k] = a[k] + i
    a[k+64] = a[k+64] + j
    a[k+8] = a[k+8] + 1
    a[k+32] = a[k+32] + 5
  end
  total = 0
  for j in 0...131
    total = total * 33 + a[j]
  end
  return total
end
kernel def main():U32
  return par_sum(257,work)
end
"""
CASES = [
    ("counters", COUNTERS, ""),
    ("last_fail", COUNTERS.replace("k+64", "k+124"), "array index out of range"),
    ("wrap_fail", COUNTERS.replace("(i + j) & 7", "i - 1"), "array index out of range"),
    ("flow", FLOW, ""),
    ("tuple", PACK, ""),
    ("records", PACK.replace("  h = par_sum", "  n = len(x)\n  h = par_sum").replace("  return h ^", "  return h + n ^"), ""),
    ("rows", PRIVATE, ""),
    ("uploaded", PRIVATE.replace("  return par_sum(193", "  return v[0][0] + par_sum(193"), ""),
    ("mixed", LARGE, ""),
    ("edge", EDGE, ""),
    ("invalid", SAFETY, "array index out of range"),
    ("zero", SAFETY.replace("return a[i]", "return 1 / (i-128)"), "division by zero"),
    ("empty", FLOW.replace("n = 4097", "n = 0").replace("4096,", "0,").replace("4095,", "0,"), ""),
    ("failed_producer", FLOW.replace("data[i]", "data[i+1]").replace("  return par_sum(n,step,x) ^ par_sum(4096,step,x) ^ par_sum(4095,step,x) ^ par_sum(0,step,x)", "  return par_sum(0,step,x)"), "array index out of range"),
]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("compiler", type=Path)
    ap.add_argument("--arch", default="sm_75")
    ap.add_argument("--sanitize", action="store_true")
    args = ap.parse_args()
    compiler = args.compiler.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="sator-worker-") as tmp:
        for name, source, error in CASES:
            path = Path(tmp, name)
            path.mkdir()
            suffix = ".exe" if os.name == "nt" else ""
            gpu = path / "build" / ("kernel" + suffix)
            cpu = path / ("cpu" + suffix)
            config = (f'build do\n  name "kernel"\n  target :cuda\n  gpu :{args.arch}\n'
                      '  source "program"\n  emit :binary, :ptx, :cubin, :sass\nend\n')
            (path / "sator.sator").write_text(config)
            (path / "program.sator").write_text(source)
            for cmd in ([compiler, "build"], [compiler, "build", "program.sator", "-o", cpu]):
                subprocess.run(cmd, cwd=path, check=True, timeout=120, stdout=subprocess.DEVNULL)
            image = gpu.with_suffix(".cubin")
            assert image.read_bytes() in gpu.read_bytes()
            assert ".entry st_worker_" in image.with_suffix(".ptx").read_text()
            for src in [path / "sator.sator", path / "program.sator", image,
                        image.with_suffix(".ptx"), image.with_suffix(".sass")]:
                src.unlink()
            ref = subprocess.run([cpu], capture_output=True, cwd=path, timeout=60)
            run = subprocess.run([gpu], capture_output=True, cwd=path, timeout=60)
            if error:
                assert ref.returncode and run.returncode and not run.stdout, run
                assert error.encode() in run.stderr, run
            else:
                assert not ref.returncode and not run.returncode, (name, ref, run)
                assert run.stdout == ref.stdout and run.stdout.endswith(b"\n"), (name, ref, run)
            print(name, error or run.stdout.decode().strip(), flush=True)
            if args.sanitize and not error and name in {"rows", "tuple", "flow", "mixed", "counters"}:
                modes = ["memcheck", "initcheck"]
                if name == "flow":
                    modes += ["racecheck", "synccheck"]
                for mode in modes:
                    out = subprocess.check_output(["compute-sanitizer", "--error-exitcode=9",
                                                   "--log-file", mode+".log", "--tool", mode, gpu],
                                                  cwd=path, timeout=120)
                    report = (path / (mode+".log")).read_text()
                    assert out == run.stdout and "0 errors" in report, (mode, out, report)
                    print(mode, report.splitlines()[-1], flush=True)


if __name__ == "__main__":
    main()
