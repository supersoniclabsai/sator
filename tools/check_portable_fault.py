"""A private synthetic compiler changes only the input to a device reader."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

from verify import ROOT


def main(tmp, opera):
    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not lean:
        raise SystemExit("expected Lean")
    empty = tmp / "empty-path"
    empty.mkdir()
    env = dict(os.environ, PATH=str(empty), SATOR_LEAN=lean, SATOR_RUSTC=str(empty / "rustc"))
    tools = tmp / "tools"
    tools.mkdir()
    for file in ["assemble_opera.py", "compile_sator.py", "verify.py"]:
        shutil.copyfile(ROOT / "tools" / file, tools / file)
    shutil.copyfile(ROOT / "lean-toolchain", tmp / "lean-toolchain")
    for folder, suffix in [("proof", "*.lean"), ("verifier", "*.lean"), ("opera", "*.sator")]:
        (tmp / folder).mkdir()
        for path in (ROOT / folder).glob(suffix):
            shutil.copyfile(path, tmp / folder / path.name)

    shutil.copyfile(ROOT / "opera/modules", tmp / "opera/modules")

    def run(*args):
        subprocess.run(args, check=True, cwd=tmp, timeout=180)

    host = ROOT / "tools/opera.mjs"
    src = tmp / "example.sator"
    src.write_text("def main(x: U4): U4\n  x + 1\nend\n# q\n")
    run(opera, "bootstrap", "-o", "seed.wasm")
    for name in ("good", "mutant"):
        if name == "mutant":
            driver = tmp / "opera/portable.sator"
            text = driver.read_text()
            call = "  mir = lower_linked(source)"
            if text.count(call) != 1:
                raise SystemExit("expected a single portable scalar reader")
            # Alter the comment only for device requests. The application Wasm,
            # reconstructed MIR, standalone writer and ELF bytes all stay valid.
            driver.write_text(text.replace(call, '  if skip == 4\n    source[len(source)-2] = "p"\n  end\n' + call))
        run(sys.executable, tools / "assemble_opera.py", "--portable", "-o", name + ".sator")
        run("node", host, "seed.wasm", name + ".sator", "-o", name + ".wasm")
        for tag in ("scalar", "elf"):
            run("node", host, name + ".wasm", src, "--entry", tag + ":main", "-o", name + "." + tag)
    run("node", host, "mutant.wasm", "mutant.sator", "-o", "again.wasm")
    faulty = (tmp / "mutant.wasm").read_bytes()
    if faulty == (tmp / "good.wasm").read_bytes() or faulty != (tmp / "again.wasm").read_bytes():
        raise SystemExit("expected a different self-reproducing compiler")
    for tag in ("scalar", "elf"):
        original = (tmp / ("good." + tag)).read_bytes()
        if not original or original != (tmp / ("mutant." + tag)).read_bytes():
            raise SystemExit("unexpected application change")
        print("synthetic", tag, len(original), "bytes unchanged", flush=True)
    out = tmp / "publication"
    result = subprocess.run([sys.executable, tools / "compile_sator.py", src, "--unified-wasm",
                             "mutant.wasm", "--elf", "-o", out], cwd=tmp, env=env, timeout=1200,
                            capture_output=True, text=True)
    if (not result.returncode or "portable target rejected: unified stage input, MIR or return mismatch"
            not in result.stderr or "TENET_ACCEPT" in result.stdout or out.exists()):
        raise SystemExit(f"unexpected synthetic verdict {result}")
    print("synthetic", result.returncode, result.stderr.strip(), "output absent", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="portable-fault-") as folder:
        main(Path(folder), Path(sys.argv[1]).resolve(strict=True))
