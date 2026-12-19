"""Check standalone PTX and Verilog writers and exercise simulated iCE40."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from check_elf import ARITH
from check_ice40 import BENCH
from verify import ROOT, verifier

# Synthetic data. Four Bool guards plus a final partial group, dead word,
# min/max, predicate reuse and multiply-add all occur in the same schedule.
FUSION = """def main(x: U32, y: U32, z: U32, a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, unused: U32): U32
  lo = if x < y
    x
  else
    y
  end
  hi = if y <= x
    x
  else
    y
  end
  alt = if x != y
    z
  else
    y
  end
  mid = lo * hi + alt
  mid + z
end
"""
TARGETS = {"verilog": "v", "ptx": "ptx"}


def simulate(tmp):
    (tmp / "tb.v").write_text(BENCH)
    cells = Path(subprocess.check_output(["yosys-config", "--datdir"], text=True).strip())
    subprocess.run(["yosys", "-q", "-p", "read_verilog adder.v; synth_ice40 -top st_ripple; "
                    "check -assert; write_verilog -noattr gates.v"], cwd=tmp, check=True, timeout=90)
    for name, files in [("RTL", ["adder.v"]), ("iCE40", [cells / "ice40/cells_sim.v", "gates.v"])]:
        subprocess.run(["iverilog", "-g2012", "-DNO_ICE40_DEFAULT_ASSIGNMENTS", "-s", "adder_tb",
                        "-o", "sim", "tb.v", *files], cwd=tmp, check=True, timeout=60)
        log = subprocess.check_output(["vvp", "sim"], cwd=tmp, text=True, timeout=60)
        if "512/512" not in log.splitlines():
            raise SystemExit(f"{name} simulation failed: {log}")
        print(name, "synthetic inputs, simulation 512/512", flush=True)


def main(tenet, tmp):
    def run(*cmd, env=None):
        subprocess.run(cmd, cwd=tmp, env=env, check=True, timeout=420)

    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not lean:
        raise SystemExit("missing Lean")
    empty = tmp / "empty"
    empty.mkdir()
    env = dict(os.environ, PATH=str(empty), SATOR_LEAN=lean, SATOR_RUSTC=str(empty / "rustc"))
    adder = ROOT / "examples/adder/ripple.sator"
    spec = adder.with_name("spec.sator")
    host = ROOT / "tools/opera.mjs"
    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    run(tenet, "evidence", adder, "--entry", "ripple", "--no-opt", "-o", "ref")
    with verifier(kernel=True) as review:
        for target in TARGETS:
            sources = [ROOT / "opera" / (name + ".sator") for name in ("text", target)]
            writer = tmp / f"{target}.sator"
            writer.write_bytes(b"\n".join(p.read_bytes() for p in sources))
            module = writer.with_suffix(".wasm")
            run("node", host, "seed.wasm", writer, "-o", module)
            verdict = review(None, "compile", sources, [], wasm=module)
            n = writer.read_bytes().count(b"kernel def ")
            if verdict.returncode or verdict.stdout != f"TENET_ACCEPT kernel-wasm {n}\n":
                raise SystemExit(verdict.stdout or "no writer verdict")
            print(target, verdict.stdout.strip(), flush=True)
    for target, ext in TARGETS.items():
        path = tmp / f"adder.{ext}"
        run(sys.executable, ROOT / "tools/compile_sator.py", adder, "--entry", "ripple",
            "--contract", spec, "--" + target, "-o", path, env=env)
        run("node", host, "seed.wasm", adder, "--" + target,
            "--entry", "ripple", "-o", f"node.{ext}")
        if not path.read_bytes() == (tmp / f"node.{ext}").read_bytes() == (tmp / f"ref/module.{ext}").read_bytes():
            raise SystemExit("three-way mismatch on " + target)
        print(target, "Lean with empty PATH, Node and Rust match", path.stat().st_size, "bytes", flush=True)
        run(tenet, "verify", adder, "--entry", "ripple", "--contract", spec, "--" + target, path)
    simulate(tmp)

    with verifier() as check:
        def expect(target, src, image, *, reject=False):
            r = check(None, "main", [src], [], **{target: image})
            if reject:
                if not r.returncode or "TENET_ACCEPT" in r.stdout or f"exact scalar {target} artifact" not in r.stdout:
                    raise SystemExit("missing device rejection: " + r.stdout)
            elif r.returncode or r.stdout != f"TENET_ACCEPT direct-{target} 0\n":
                raise SystemExit(r.stdout or "no direct verdict")
            print("synthetic", src.name, image.name, r.returncode, r.stdout.strip(), flush=True)

        for name, text in [("arith", ARITH), ("fusion", FUSION),
                           ("constant", "def main(x: U32): U32\n  4294967295\nend\n"),
                           ("bit", "def main(x: Bool): Bool\n  x ^ true\nend\n")]:
            src = tmp / f"{name}.sator"
            src.write_text(text)
            run(tenet, "evidence", src, "--no-opt", "-o", name)
            for target, ext in TARGETS.items():
                image = tmp / f"{name}.{ext}"
                run("node", host, "seed.wasm", src, "--" + target, "-o", image)
                if image.read_bytes() != (tmp / name / f"module.{ext}").read_bytes():
                    raise SystemExit(f"synthetic {name} mismatch on {target}")
                expect(target, src, image)
                if name == "fusion":
                    expect(target, src, tmp / f"arith.{ext}", reject=True)
                if name == "arith":
                    old, new = (b"setp.eq.u32", b"setp.ne.u32") if target == "ptx" else (b" == ", b" != ")
                    bad = tmp / f"wrong.{ext}"
                    data = image.read_bytes()
                    if old not in data:
                        raise SystemExit("missing predicate")
                    bad.write_bytes(data.replace(old, new))
                    expect(target, src, bad, reject=True)
        ptx = (tmp / "fusion.ptx").read_text()
        if (ptx.count("@%p trap;") != 2 or "ld.global.u32 %v8," in ptx or
                any(ins not in ptx for ins in ["mad.lo.u32", "min.u32", "max.u32", "selp.b32"])):
            raise SystemExit("synthetic fusion or grouped guard missing")
        print("synthetic PTX fusion, liveness and two Boolean guards", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        main(Path(sys.argv[1]).resolve(), Path(directory))
