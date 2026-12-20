"""Package the self-hosting OPERA compiler as one reviewable SATOR source."""
import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "opera"


def modules(devices, native):
    templates = []
    for line in (ROOT / "modules").read_text(encoding="ascii").splitlines():
        fields = line.partition("#")[0].split()
        if not fields:
            continue
        profile, name, *renames = fields
        if profile in ("template", "runtime"):
            if native:
                path, = renames
                source = (ROOT / path).read_bytes()
                if profile == "runtime":
                    templates.append(source)
                templates.append(template(name, source))
            continue
        if profile not in ("core", "device"):
            raise ValueError(f"unknown OPERA module profile {profile}")
        if profile == "device" and not devices:
            continue
        source = (ROOT / (name + ".sator")).read_bytes()
        for rename in renames:
            old, new = rename.split("=")
            if old == "compile" and (source.count(b"compile(") != 1 or b"kernel def compile(" not in source):
                raise ValueError(f"ambiguous compile declaration in {name}.sator")
            source = source.replace((old + "(").encode(), (new + "(").encode())
        yield source
    if native:
        for path in sorted((ROOT / "native").glob("*.sator")):
            yield path.read_bytes()
        yield from templates


def template(name, source):
    """Embed runtime text as ordinary SATOR calls so later stages need no files."""
    def literal(word):
        if all(32 <= c <= 126 and c not in (34, 92) for c in word):
            return '"' + word.decode("ascii") + '"'
        return "0x" + word.hex()

    if b"\0" in source:
        raise ValueError(f"unexpected NUL in {name}")
    body = [f"kernel def {name}(out: Mut(U32)): Unit"]
    for start in range(0, len(source), 12):
        chunk = source[start:start + 12]
        words = [literal(chunk[i:i+4]) for i in range(0, len(chunk), 4)]
        call = ("text", "pair", "triple")[len(words) - 1]
        body.append(f"  {call}(out, {', '.join(words)})")
    return ("\n".join(body) + "\nend\n").encode("ascii")


def assemble(portable=False, native=False):
    parts = list(modules(portable or native, native))
    if native:
        return b"\n".join(parts)
    parts.append((ROOT / ("portable.sator" if portable else "driver.sator")).read_bytes())
    return b"\n".join(parts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-o", required=True, type=Path, dest="output")
    profiles = parser.add_mutually_exclusive_group()
    profiles.add_argument("--native", action="store_true", help="include the native OPERA driver and writers")
    profiles.add_argument("--portable", action="store_true", help="embed the scalar and F64 device writers")
    args = parser.parse_args()
    if args.output.suffix != ".sator":
        parser.error("expected a new .sator output")
    source = assemble(args.portable, args.native)
    try:
        with args.output.open("xb") as f:
            f.write(source)
    except OSError as error:
        raise SystemExit(str(error)) from error
    print(f"OPERA wrote {args.output} ({len(source)} bytes)")
