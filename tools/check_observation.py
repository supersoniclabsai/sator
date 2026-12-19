"""Cross-check concrete scalar outputs against a separately loaded source."""
from pathlib import Path
import subprocess
import sys
import tempfile

from verify import ROOT, verifier


def main(tenet, tmp):
    source = tmp / "choice.sator"
    source.write_text("""def main(x: U32, b: Bool): U32
  if b
    x + 1
  else
    x - 1
  end
end
law changes(x: U32, b: Bool)
  main(x, b) != x
end
""", encoding="utf8")
    bundle = tmp / "choice"
    subprocess.run([tenet, "evidence", source, "-o", bundle], check=True)
    with verifier() as verify:
        cases = [
            (0, [4294967295, 1], None),
            (4294967295, [0, 0], None),
            (42, [41, 1], None),
            (43, [41, 1], "result mismatch"),
            (42, [41, 0], "result mismatch"),
            (40, [41, 2], "argument type"),
            (0, [4294967296, 1], "expected decimal U32"),
            (4294967296, [4294967295, 1], "expected decimal U32"),
            (0, [4294967295], "argument count"),
            (0, [4294967295, 1, 0], "argument count"),
        ]
        for value, args, error in cases:
            r = verify(bundle, "main", [source], [], (value, args))
            print("synthetic", args, "=>", value, r.returncode, r.stdout.strip(), flush=True)
            if error is None:
                if r.returncode or r.stdout != "TENET_ACCEPT observation 1\n":
                    raise SystemExit("valid observation rejected")
            elif not r.returncode or error not in r.stdout or "TENET_ACCEPT" in r.stdout:
                raise SystemExit("missing expected rejection")
    cli = subprocess.check_output([tenet, "verify", source, "--evidence", bundle,
                                   "--result", "42", "--", "41", "1"], text=True)
    if cli != "verified scalar main (1 law, 9 artifacts), result 42\n":
        raise SystemExit(f"unexpected synthetic CLI result {cli!r}")
    print("synthetic", cli.strip(), flush=True)
    sator = tenet.with_name("sator" + tenet.suffix)
    answer = subprocess.check_output([sator, "run", ROOT / "examples/adder/ripple.sator",
                                      "--contract", ROOT / "examples/adder/spec.sator",
                                      "--entry", "ripple", "--verified", "--", "15", "15", "1"],
                                     text=True)
    if answer != "31\n":
        raise SystemExit(f"unexpected adder result {answer!r}")
    print("ripple(15, 15, 1) =", answer.strip())


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="tenet-observation-") as work:
        main(Path(sys.argv[1]).resolve(strict=True), Path(work))
