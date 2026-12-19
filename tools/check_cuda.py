"""Run device tests against the installed CUDA driver and toolkit."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

SOURCE = Path(__file__).resolve().parent
SCALAR = """def sat(a : U32, b : U32) : U32
  s = a + b
  if s < b
    4294967295
  else
    s
  end
end
"""
DENSE = """def layer(x : Tensor(F32,129,131), w : Tensor(F32,131,137), b : Tensor(F32,1,137)) : Tensor(F32,129,137)
  product = matmul(x, w)
  relu(add(product, b))
end
"""
EDGE = """def edge(x : Tensor(F32,1,16)) : Tensor(F32,1,16)
  x
end
"""
MIXED = """def mixed(a:Tensor(F32,2,1), b:Tensor(F32,1,3)):Tensor(F32,1,1)
  mass = mul(a,b)
  sum_cols(sum_rows(transpose(mass)))
end
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("compiler", type=Path)
    ap.add_argument("--arch", default="native", help="sm_75 or native")
    ap.add_argument("--sanitize", action="store_true")
    args = ap.parse_args()
    st = args.compiler.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="sator-gpu-") as work:
        def run(*cmd):
            subprocess.run(cmd, cwd=work, check=True, timeout=240)

        path = Path(work)
        arch = args.arch
        if arch == "native":
            cap = subprocess.check_output(
                ["nvidia-smi", "--query-gpu=compute_cap", "--format=csv,noheader"],
                text=True, timeout=30).splitlines()[0].strip()
            arch = "sm_" + cap.replace(".", "")
        for entry, src in (("sat", SCALAR), ("layer", DENSE), ("edge", EDGE), ("mixed", MIXED)):
            lib = ", :library" if entry != "sat" else ""
            header = (f"build do\n  entry :{entry}\n  gpu :{arch}\n  target :cuda\n"
                      f"  emit :ptx, :cubin, :sass{lib}\nend\n")
            (path / f"{entry}.sator").write_text(header + src)
            run(st, "build", entry + ".sator")
            image = path / "build" / (entry + ".cubin")
            listing = (path / "build" / (entry + ".sass")).read_text()
            assert arch in listing and "EXIT" in listing
            assert listing == subprocess.check_output(
                [os.getenv("SATOR_NVDISASM", "nvdisasm"), "-c", image], text=True, timeout=30)
            if lib:
                suffix = ".dll" if os.name == "nt" else ".so"
                assert image.read_bytes() in (path / "build" / (entry + suffix)).read_bytes()
        run(st, "cuda", "layer.sator", "--entry", "layer", "-o", "layer.cu")
        run(st, "cuda", "edge.sator", "--entry", "edge", "-o", "edge.cu")
        assert "__shared__" in (path / "layer.cu").read_text()
        shutil.copyfile(SOURCE / "check_cuda.cu", path / "check.cu")
        exe = path / ("gpu.exe" if os.name == "nt" else "gpu")
        run("nvcc", "-O3", "-std=c++17", "-arch=" + arch, "--fmad=false", "--ftz=false", "-Xcompiler=-ffp-contract=off",
            "-lineinfo", "check.cu", "edge.cu", "-lcuda", "-o", exe)
        for i in range(3):
            run(exe, str(i))
        cpu = (path / "reference.bin").read_bytes()
        assert cpu and all((path / f"trial{i}.bin").read_bytes() == cpu for i in range(3))
        print(f"CPU, PTX, native images and CUDA agree on {len(cpu)} bytes across three trials")
        if args.sanitize:
            for mode in ["memcheck", "racecheck", "synccheck"]:
                run("compute-sanitizer", "--error-exitcode=9", "--tool", mode, exe, "test")


if __name__ == "__main__":
    main()
