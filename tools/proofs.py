"""Rebuild the proof DAG and audit every theorem in the Sator namespace."""
import argparse
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "proof"
CHECK = """open Lean
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, ci) in env.constants.toList do
    unless (`Sator).isPrefixOf name do continue
    if ci.isAxiom then
      throwError "unexpected declared axiom {name}"
    unless ci.isTheorem do continue
    count := count + 1
    let deps ← Lean.collectAxioms name
    for ax in deps do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {name}"
  if count == 0 then throwError "no Sator theorems"
  logInfo m!"checked dependencies of {count} theorems"
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", action="store_true", help="exclude Mathlib-dependent modules")
    parser.add_argument("--lean", default=os.environ.get("SATOR_LEAN", "lean"))
    args = parser.parse_args()
    lean = args.lean
    if os.path.sep in lean or "/" in lean:
        lean = str(Path(lean).resolve(strict=True))
    version = subprocess.check_output([lean, "--version"], encoding="utf8")
    if not version.startswith("Lean (version 4.36.0,"):
        raise SystemExit("expected Lean 4.36.0")
    print(version.strip())
    imports = {}
    for src in sorted(SOURCE.glob("*.lean")):
        text = src.read_text(encoding="utf8")
        imports[src.stem] = set(re.findall(r"^import\s+(\S+)", text, re.M))
    graph = {name: deps.intersection(imports) for name, deps in imports.items()}
    if not graph:
        raise SystemExit("missing proof modules")
    with tempfile.TemporaryDirectory(prefix="sator-proof-") as tmp:
        def run(*argv):
            result = subprocess.run(
                [lean, "-DwarningAsError=true", "-M4096", *argv],
                cwd=SOURCE, env=env, text=True, encoding="utf8",
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if result.returncode:
                raise SystemExit(result.stdout or f"Lean exited with {result.returncode}")
            return result.stdout

        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [tmp, env.get("LEAN_PATH")]))
        compiled = []
        for name in TopologicalSorter(graph).static_order():
            if args.core and (any(dep.startswith("Mathlib.") for dep in imports[name])
                              or graph[name].difference(compiled)):
                continue
            run("-o", str(Path(tmp, name+".olean")), name+".lean")
            compiled.append(name)
            print("checked", name, flush=True)
        audit = Path(tmp, "Audit.lean")
        audit.write_text("import Lean\n" + "".join(f"import {name}\n" for name in compiled)
                         + "\n" + CHECK, encoding="utf8")
        print(run("-DmaxHeartbeats=20000000", str(audit)), end="")
        print(f"{len(compiled)} modules passed")


if __name__ == "__main__":
    main()
