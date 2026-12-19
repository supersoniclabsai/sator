"""Run the external Lean gate and compare compiled results with a U32 oracle."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BIN = Path(sys.argv[1] if len(sys.argv) > 1 else ROOT / "target/debug").resolve()
SOURCE = (ROOT / "examples/induction.sator").read_text(encoding="utf-8")
SECOND = """
kernel def count(n: U32): U32
  law identity : count(n) == n by induction n
  if n == 0
    return 0
  else
    return count(n - 1) + 1
  end
end
"""

with tempfile.TemporaryDirectory(prefix="sator-induction-") as temporary:
    src = Path(temporary, "odds.sator")
    out = Path(temporary, "odds.exe")
    src.write_text(SOURCE + SECOND, encoding="utf-8")
    subprocess.run([BIN / "tenet", "prove", src], check=True)
    build = [BIN / "opera", "build", src, "--entry", "odds", "-o", out]
    subprocess.run(build, check=True)
    mask = (1 << 32) - 1
    cases = 0
    for n in [0, 1, 2, 12, 255, 65535, 65536, mask - 1, mask]:
        for offset in [0, 1, mask]:
            result = int(subprocess.check_output([out, str(n), str(offset)], timeout=10))
            expected = (n * n + offset) & mask
            if result != expected:
                raise SystemExit(f"odds({n}, {offset}) returned {result}, expected {expected}")
            cases += 1
    print(f"{cases} compiled U32 input pairs passed", flush=True)
    out.unlink()
    for name, before, after in [
        ("base", "return offset", "return offset + 1"),
        ("step", "2 * n - 1", "2 * n - 2"),
        ("specification", "n * n + offset", "n * n"),
        ("second law", "== n by", "== n + 1 by"),
    ]:
        text = SOURCE + SECOND
        if text.count(before) != 1:
            raise SystemExit(f"ambiguous mutation in {name}")
        src.write_text(text.replace(before, after), encoding="utf-8")
        result = subprocess.run(build, capture_output=True, text=True)
        if not result.returncode or out.exists() or "unproved obligations" not in result.stderr:
            raise SystemExit(f"expected Lean rejection and no binary for {name}: {result.stderr}")
        print(f"rejected incorrect {name} before emission", flush=True)
