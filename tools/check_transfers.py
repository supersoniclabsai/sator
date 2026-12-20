"""Reject synthetic internal corruptions with byte-identical Wasm outputs."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from verify import ROOT


def main(tmp, opera):
    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not lean:
        raise SystemExit("expected Lean")
    tools = tmp / "tools"
    tools.mkdir()
    for name in ("assemble_opera.py", "compile_sator.py", "verify.py"):
        shutil.copyfile(ROOT / "tools" / name, tools / name)
    shutil.copyfile(ROOT / "lean-toolchain", tmp / "lean-toolchain")
    for folder in ("proof", "verifier", "opera"):
        (tmp / folder).mkdir()
        for pattern in ("*.lean", "*.sator"):
            for file in (ROOT / folder).glob(pattern):
                shutil.copyfile(file, tmp / folder / file.name)

    shutil.copyfile(ROOT / "opera/modules", tmp / "opera/modules")

    def run(*cmd):
        subprocess.run(cmd, check=True, timeout=180, cwd=tmp)

    def compile_node(compiler, source, output, entry="compile"):
        run("node", ROOT / "tools/opera.mjs", compiler, source, "--entry", entry, "-o", output)
        return (tmp / output).read_bytes()

    seed = tmp / "seed.wasm"
    run(opera, "bootstrap", "-o", seed)
    run(sys.executable, tools / "assemble_opera.py", "-o", "original.sator")
    compile_node(seed, "original.sator", "original.wasm")

    # Private checkout with a faulty dispatcher. All other compiler
    # stages and the entire reviewer are unchanged. Scalar true has
    # result type 1 and tag 1 (Bool), with no parameters and one
    # instruction. Type 0 and tag 0 encode the U32 literal one instead.
    driver = tmp / "opera/driver.sator"
    before = driver.read_text()
    scalar = "  mir = lower_linked(source)"
    fp = "    return lower64(source)"
    if before.count(scalar) != 1 or before.count(fp) != 1:
        raise SystemExit("expected one call to each application reader")
    changed = before.replace(scalar, scalar + "\n  mir[4] = 0\n  mir[9] = 0")
    # Mutate one character in a comment before passing the input to lower64.
    driver.write_text(changed.replace(fp, '    source[len(source) - 2] = "p"\n' + fp))
    run(sys.executable, tools / "assemble_opera.py", "-o", "faulty.sator")
    mutant = compile_node(seed, "faulty.sator", "faulty.wasm")
    if mutant == (tmp / "original.wasm").read_bytes():
        raise SystemExit("synthetic defect did not change the compiler")
    if mutant != compile_node("faulty.wasm", "faulty.sator", "again.wasm"):
        raise SystemExit("synthetic compiler failed to reproduce itself")
    print("synthetic faulty compiler regenerated itself byte-for-byte", flush=True)

    isolated = tmp / "no-tools"
    isolated.mkdir()
    env = dict(os.environ, PATH=str(isolated), SATOR_LEAN=lean, SATOR_RUSTC=str(isolated / "rustc"))
    for key, text, opts in [
        ("scalar", "def main(): Bool\n  true\nend\n", []),
        ("binary64", "kernel def main(): F64\n  return 1.0f64\nend\n# q\n", ["--binary64", "--result", "1"]),
    ]:
        src = tmp / (key + ".sator")
        src.write_text(text)
        good = compile_node("original.wasm", src, key + "-good.wasm", key + ":main")
        bad = compile_node("faulty.wasm", src, key + "-bad.wasm", key + ":main")
        if bad != good:
            raise SystemExit("synthetic defect changed application bytes")
        print("synthetic", key, "unchanged Wasm bytes", len(good), flush=True)
        out = tmp / (key + "-publication.wasm")
        result = subprocess.run([sys.executable, tools / "compile_sator.py", src,
                                 "--unified-wasm", "faulty.wasm", *opts, "-o", out],
                                env=env, cwd=tmp, text=True, capture_output=True, timeout=900)
        if (not result.returncode or "unified stage input, MIR or return mismatch" not in result.stderr
                or "TENET_ACCEPT" in result.stdout or out.exists()):
            raise SystemExit(f"unexpected transfer verdict {result}")
        print("synthetic", key, result.returncode, result.stderr.strip(), "output absent", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="opera-transfer-") as d:
        main(Path(d), Path(sys.argv[1]).resolve(strict=True))
