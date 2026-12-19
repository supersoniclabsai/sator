"""Compile OPERA's own SATOR comparison decisions with its SATOR Wasm writer."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from verify import ROOT, verifier

# Both engines evaluate exactly the same synthetic boundary corpus.
RUST = """
mod comparison;
fn main() {
    let words = [0, 1, 2, 3, 0x55555555, 0xaaaaaaaa, 0x7fffffff, 0x80000000, u32::MAX-1, u32::MAX];
    for a in words {
        for b in words {
            for c in words {
                for d in words {
                    println!("{} {}", comparison::decide_lt(a,b,c,d), u32::from(comparison::disjoint(a,b,c,d)));
                }
            }
        }
    }
}
"""
NODE = """
const fs = require('fs');
function load(name) {
  const module = new WebAssembly.Module(fs.readFileSync(name + '.wasm'));
  if (WebAssembly.Module.imports(module).length) throw Error('unexpected imports');
  return new WebAssembly.Instance(module).exports[name];
}
const lt = load('decide_lt'), disjoint = load('disjoint');
const words = [0, 1, 2, 3, 0x55555555, 0xaaaaaaaa, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff];
for (let a of words) for (let b of words) for (let c of words) for (let d of words) {
  let x = lt(a,b,c,d), y = disjoint(a,b,c,d);
  if (x !== (b < c ? 1 : d <= a ? 0 : 2)) throw Error('order '+[a,b,c,d]);
  if (y !== Number(((a & ~d) | (c & ~b)) !== 0)) throw Error('mask '+[a,b,c,d]);
  console.log(x, y);
}
"""


def main(tenet, tmp):
    sator = tenet.with_name("sator" + tenet.suffix)
    src = ROOT / "opera/comparison.sator"
    law = ROOT / "opera/comparison_contract.sator"
    host = tmp / "comparison.rs"
    host.write_bytes((ROOT / "src/mir/comparison.rs").read_bytes())
    for name in ["decide_lt", "disjoint"]:
        bundle, module = tmp / name, tmp / (name + ".wasm")
        args = [src, "--contract", law, "--entry", name]
        subprocess.run([sator, "build", *args, "--target", "wasm", "--verified", "-o", module],
                       check=True)
        subprocess.run([tenet, "evidence", *args, "-o", bundle], check=True)
        original = bundle / "module.wasm"
        if original.read_bytes() != module.read_bytes():
            raise SystemExit(f"wrong SATOR output for {name}")
        original.write_bytes(module.read_bytes())
        print(name, module.stat().st_size, "identical bytes", flush=True)

    # Re-bind the published Wasm modules and the actual Rust text to one
    # reviewed implementation and its two universal contracts.
    with verifier(bootstrap=True) as review:
        result = review(src, law, tmp / "decide_lt", tmp / "disjoint", host)
        if result.returncode or result.stdout != "TENET_ACCEPT bootstrap 2\n":
            raise SystemExit(result.stdout or "missing bootstrap verdict")
        print(result.stdout.strip(), flush=True)

    (tmp / "runner.rs").write_text(RUST, encoding="ascii")
    exe = tmp / ("runner.exe" if os.name == "nt" else "runner")
    subprocess.run([os.environ.get("SATOR_RUSTC", "rustc"), "--edition=2021", "-Dwarnings",
                    "runner.rs", "-o", exe], cwd=tmp, check=True)
    rust = subprocess.check_output([exe], cwd=tmp, text=True)
    wasm = subprocess.check_output(["node", "-e", NODE], cwd=tmp, text=True)
    if rust != wasm or len(rust.splitlines()) != 10000:
        raise SystemExit("different optimizer decisions")
    print("10000 synthetic tuples, 20000 matching Rust and Wasm decisions")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="opera-compiler-") as tmp:
        main(Path(sys.argv[1]).resolve(strict=True), Path(tmp))
