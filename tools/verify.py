"""Run the independent Lean checker from a reviewed checkout, without Rust."""
import argparse
from contextlib import contextmanager
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


@contextmanager
def verifier(*, bootstrap=False):
    lean = os.environ.get("SATOR_LEAN", "lean")
    if os.path.dirname(lean):
        lean = str(Path(lean).resolve(strict=True))
    with tempfile.TemporaryDirectory(prefix="tenet-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp,
                   ELAN_TOOLCHAIN=(ROOT / "lean-toolchain").read_text().strip())
        opts = dict(cwd=tmp, env=env, text=True, encoding="utf8",
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

        def run(*args):
            return subprocess.run([lean, *args], **opts)

        version = run("--version")
        if version.returncode or not version.stdout.startswith("Lean (version 4.36.0,"):
            raise SystemExit("expected Lean 4.36.0")

        # Assemble only the transitive imports of the reviewed model. Never
        # open a module from the project, current directory or evidence.
        modules = ["import Std\n"]
        seen = {"Std"}

        def visit(name):
            if name in seen:
                return
            seen.add(name)
            source = (ROOT / "proof" / (name + ".lean")).read_text(encoding="utf8")
            for dep in re.findall(r"^import (\w+)", source, re.M):
                visit(dep)
            modules.append(re.sub(r"^(import |#print ).*$", "", source, flags=re.M))

        visit("Bootstrap")
        visit("Observation")
        visit("ArithmeticRewrite")
        visit("TruthTable")
        Path(tmp, "Verdict.lean").write_text("\n".join(modules), encoding="utf8")
        flags = ["-M4096", "-DwarningAsError=true"]
        build = run(*flags, "-o", "Verdict.olean", "Verdict.lean")
        if build.returncode or build.stdout:
            raise SystemExit(build.stdout or "verifier build failed")

        def verify(bundle, entry, sources, contracts, observation=None):
            paths = [str(Path(p).absolute()) for p in [*sources, *contracts]]
            if observation is not None:
                result, args = observation
                paths.extend(["observe", str(result), *map(str, args)])
            return run(*flags, "--run", ROOT / "verifier/Main.lean", lean,
                       Path(bundle).absolute(), entry, str(len(sources)), *paths)

        def check_module(src, contract, order, masks, module):
            paths = [str(Path(p).absolute()) for p in (src, contract, order, masks, module)]
            return run(*flags, "--run", ROOT / "verifier/Main.lean",
                       lean, "--bootstrap", *paths)

        yield check_module if bootstrap else verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", nargs="+")
    parser.add_argument("--entry", default="main")
    parser.add_argument("--contract", action="append", default=[])
    parser.add_argument("--evidence", required=True)
    parser.add_argument("--result")
    parser.add_argument("--arg", action="append", default=[])
    args = parser.parse_args()
    if args.arg and args.result is None:
        parser.error("--arg requires --result")
    obs = None if args.result is None else (args.result, args.arg)
    kind = "scalar" if obs is None else "observation"
    with verifier() as verify:
        result = verify(args.evidence, args.entry, args.sources, args.contract, obs)
    if result.returncode or not re.fullmatch(rf"TENET_ACCEPT {kind} [0-9]+\n", result.stdout):
        raise SystemExit(result.stdout or "missing verdict")
    print(result.stdout, end="")


if __name__ == "__main__":
    main()
