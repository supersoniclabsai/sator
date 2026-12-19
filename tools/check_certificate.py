"""Check a generated scalar certificate, then reject one change per witness.

Run python3 tools/check_certificate.py target/release/sator with Lean 4.36.0.
The witnesses cover both complete relocatable objects and standalone
executable layouts. The OS loader and startup behavior remain external.
This test never executes the modified artifacts.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


SOURCE = """def checked(x : U32, y : U32, z : U32, a : Bool, b : Bool, c : Bool, d : Bool, e : Bool) : U32
  t = x * y + z
  t + 0
end
"""
MARKER = "open Sator Sator.Core Sator.Laws Sator.Certificate\n"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORTS = ("stValid", "stNative", "stExact", "stAgreement")
FLAGS = ("--json", "-DwarningAsError=true", "-DmaxHeartbeats=2000000",
         "-DmaxRecDepth=4096", "-M4096")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def replace_field(script, name, change):
    """Replace one declaration value while preserving every proof statement."""
    declaration = re.compile(rf"^(?:noncomputable )?def {name} : .*? := (.+)$", re.MULTILINE)
    matches = list(declaration.finditer(script))
    require(len(matches) == 1, f"expected one definition of {name}")
    start, end = matches[0].span(1)
    value = script[start:end]
    modified = change(value)
    require(value != modified, f"unchanged {name}")
    return script[:start] + modified + script[end:]


def flip_byte(value, index):
    data = json.loads(value)
    require(data and all(type(b) is int and 0 <= b < 256 for b in data),
            "malformed byte witness")
    data[index] ^= 1
    return json.dumps(data)


def body_bytes(script):
    match = re.search(r"^def stX86 : List Nat := (.+)$", script, re.MULTILINE)
    require(match, "missing x86 payload")
    return bytes(json.loads(match[1]))


def repack_objects(script):
    """Regenerate valid file envelopes around intentionally altered sections.

    Only negative tests use these expressions. Clean witnesses carry literal
    bytes and must match the complete serialized form independently.
    """
    for name, expr in (
        ("stELF", "ObjectBytes.elf stLabel stTypes stRet stSysV"),
        ("stCOFF", "ObjectBytes.coff stLabel stTypes stRet stWin stUnwind"),
    ):
        script = replace_field(script, name, lambda _: expr)
    return script


def change_body(script, new):
    """Repack all four files so that only the execution proof can fail."""
    old = body_bytes(script)
    require(old and old != new, "unchanged body")

    def rewrite_wrapper(value):
        section = bytes(json.loads(value))
        start = len(section) - 8 - len(old)
        require(start > 0 and section[start:-8] == old and section[-1] == 0xc3,
                "mismatched object text")
        return json.dumps(list(section[:start] + new + section[-8:]))

    for name in ("stSysV", "stWin"):
        script = replace_field(script, name, rewrite_wrapper)
    for name, win in (("stLinux", "false"), ("stWindows", "true")):
        image = f"Startup.chunks {win} stTypes (stTypes.length + stTarget.code.length) stX86"
        script = replace_field(script, name, lambda _: image)
    return repack_objects(replace_field(script, "stX86", lambda _: json.dumps(list(new))))


def literal_bytes(script, name):
    m = re.search(rf"^(?:noncomputable )?def {name} : (List Nat|List \(List Nat\)) := (.+)$",
                  script, re.MULTILINE)
    require(m, f"missing {name} bytes")
    data = json.loads(m[2])
    if m[1] != "List Nat":
        return b"".join(map(bytes, data))
    return bytes(data)


def read(raw, pos, size=4):
    return int.from_bytes(raw[pos:pos+size], "little")


def image_mutations(script):
    linux = literal_bytes(script, "stLinux")
    windows = literal_bytes(script, "stWindows")
    body = body_bytes(script)
    require(linux.count(body) == windows.count(body) == 1, "expected a distinct payload")
    entry = read(linux, 24, 8)
    text = read(windows, 412)
    imports = read(windows, 452)
    require(entry == 176 and text == 512 and imports+512 == len(windows), "unknown layout")
    for desc, name, field, index, mask in (
        ("ELF process entry", "stLinux", "elfImage", 24, 1),
        ("ELF writable code", "stLinux", "elfImage", 68, 2),
        ("ELF executable stack", "stLinux", "elfImage", 124, 1),
        ("ELF argc branch", "stLinux", "elfImage", entry+19, 1),
        ("ELF payload copy", "stLinux", "elfImage", linux.index(body), 1),
        ("ELF decimal output", "stLinux", "elfImage", linux.index(body)+len(body)+7, 1),
        ("PE entry RVA", "stWindows", "peImage", 168, 1),
        ("PE data execution prevention", "stWindows", "peImage", 223, 1),
        ("PE writable code", "stWindows", "peImage", 431, 128),
        ("PE command line import", "stWindows", "peImage", text+6, 1),
        ("PE payload copy", "stWindows", "peImage", windows.index(body), 1),
        ("PE lookup table", "stWindows", "peImage", imports+40, 1),
        ("PE address table", "stWindows", "peImage", imports+80, 1),
        ("PE imported name", "stWindows", "peImage", windows.index(b"WriteFile"), 1),
        ("PE base relocation", "stWindows", "peImage", imports+256, 1),
        ("PE final padding", "stWindows", "peImage", -1, 1),
    ):
        def change(value):
            parts = json.loads(value)
            pos = index if index >= 0 else sum(map(len, parts)) + index
            for part in parts:
                if pos < len(part):
                    part[pos] ^= mask
                    return json.dumps(parts)
                pos -= len(part)
            raise SystemExit(f"missing byte in {field}")
        yield desc, replace_field(script, name, change), name

    def wrong_split(value):
        parts = json.loads(value)
        parts[1].insert(0, parts[0].pop())
        return json.dumps(parts)
    yield "PE start offset", replace_field(script, "stWindows", wrong_split), "stWindows"


def object_mutations(script):
    elf = literal_bytes(script, "stELF")
    coff = literal_bytes(script, "stCOFF")
    # The first ELF section header is null. The .text header follows it.
    text = read(elf, 40, 8) + 64
    relocations = read(coff, 124)
    table = read(coff, 8)
    require(elf[:4] == b"\x7fELF" and read(elf, text+24, 8) == 64, "unexpected ELF")
    require(read(coff, 0, 2) == 0x8664 and relocations+30 == table, "unexpected COFF")
    for desc, name, field, offset in (
        ("ELF padding", "stELF", "elfObject", 15),
        ("ELF section table", "stELF", "elfObject", 40),
        ("ELF writable text", "stELF", "elfObject", text+8),
        ("ELF text offset", "stELF", "elfObject", text+24),
        ("ELF text size", "stELF", "elfObject", text+32),
        ("ELF typed alias", "stELF", "elfObject", elf.index(b"stl_")+4),
        ("COFF time stamp", "stCOFF", "coffObject", 4),
        ("COFF external symbol", "stCOFF", "coffObject", table+8),
        ("COFF unwind relocation", "stCOFF", "coffObject", relocations+24),
        ("COFF long name", "stCOFF", "coffObject", table+36+4),
        ("COFF typed alias", "stCOFF", "coffObject", coff.index(b"stl_")+4),
    ):
        broken = replace_field(script, name, lambda v: flip_byte(v, offset))
        yield desc, broken, "stFiles." + field
    yield "truncated ELF", replace_field(
        script, "stELF", lambda _: json.dumps(list(elf[:-1]))
    ), "stFiles.elfObject"
    yield "trailing COFF", replace_field(
        script, "stCOFF", lambda _: json.dumps(list(coff) + [0])
    ), "stFiles.coffObject"


def mutations(script):
    body = body_bytes(script)
    require(".registers [" in script and body.startswith(b"\x8b\x04\x24"),
            "expected an allocated body starting with parameter zero")
    for name, code in (
        ("wrong input register", body[:1] + bytes([0x0c]) + body[2:]),
        ("misaligned address", bytes.fromhex("8b 44 24 01") + body[3:]),
        ("negative disp8", bytes.fromhex("8b 44 24 80") + body[3:]),
        ("negative disp32", bytes.fromhex("8b 84 24 fc ff ff ff") + body[3:]),
        ("out-of-frame load", bytes.fromhex("8b 44 24 28") + body[3:]),
        ("parameter write", body + bytes.fromhex("89 04 24")),
        ("out-of-frame write", body + bytes.fromhex("89 44 24 28")),
        ("uninitialized dead load", body + bytes.fromhex("8b 4c 24 20")),
        ("clobber caller's EBX", body + bytes.fromhex("bb 00 00 00 00")),
        ("write to ESP", body + bytes.fromhex("bc 00 00 00 00")),
        ("truncated instruction", body[:-1]),
        ("trailing opcode", body + bytes([0x90])),
    ):
        yield name, change_body(script, code), "stNative"

    # Alter independent prologue bytes, the unwind prologue size and a
    # Wasm instruction in the body. Keep decimal values within byte range.
    for name, field, index in (
        ("stSysV", "elfText", 0),
        ("stWin", "coffText", 0),
        ("stUnwind", "unwind", 1),
        ("stWasm", "wasm", -6),
    ):
        changed = replace_field(script, name, lambda v: flip_byte(v, index))
        yield name, repack_objects(changed) if name != "stWasm" else changed, "stFiles." + field

    yield from object_mutations(script)
    yield from image_mutations(script)

    # These changes leave the payload intact but corrupt argument staging
    # or the return sequence. Include a register and a stack argument.
    for name, field, old, new in (
        ("stSysV", "elfText", "8b c7", "8b c6"),
        ("stWin", "coffText", "85 c0 0f 95 c0", "85 c0 0f 94 c0"),
        ("stWin", "coffText", "8b 84 24", "8b 84 20"),
        ("stSysV", "elfText", "48 81 c4", "48 81 ec"),
    ):
        def replace(value):
            raw = bytes(json.loads(value))
            data = raw.replace(bytes.fromhex(old), bytes.fromhex(new), 1)
            require(data != raw and body in data, "expected isolated wrapper edit")
            return json.dumps(list(data))
        changed = repack_objects(replace_field(script, name, replace))
        yield f"{name} {old}", changed, "stFiles." + field

    # Each replacement still parses as Lean. The PTX change rejects a
    # canonical true input by changing one comparison in the Bool guard.
    for name, old, new in (
        ("stC", 'lit "*"', 'lit "+"'),
        ("stRTL", 'lit "*"', 'lit "+"'),
        ("stPTX", 'lit "gt"', 'lit "ge"'),
    ):
        yield name, replace_field(script, name, lambda v: v.replace(old, new, 1)), name

    # The optimizer drops the add-zero. Changing the source constant
    # keeps both bodies well typed and every emitted witness intact.
    target = re.search(r"^def stTarget : Body := (.+)$", script, re.MULTILINE)
    require(target and ".word 0" not in target[1], "expected fusion to remove the zero")
    yield "fusion", replace_field(
        script, "stOriginal", lambda v: v.replace(".word 0", ".word 1", 1)
    ), None


def register_mutations(script):
    body = body_bytes(script)
    for name, old, new in (
        ("REX.R", "45 6b d2 80", "41 6b d2 80"),
        ("short signed multiplier", "45 6b d2 80", "45 6b d2 7f"),
        ("long signed multiplier", "45 69 c9 7f ff ff ff", "45 69 c9 7f 00 00 00"),
        ("SETcc condition", "41 0f 92 c0", "41 0f 93 c0"),
        ("MOVZX source", "45 0f b6 c0", "45 0f b6 c1"),
        ("CMOV polarity", "41 0f 45 d1", "41 0f 44 d1"),
    ):
        pattern = bytes.fromhex(old)
        require(body.count(pattern) == 1, f"missing unique {name} instruction")
        yield name, change_body(script, body.replace(pattern, bytes.fromhex(new))), "stNative"


def spill_mutations(script):
    body = body_bytes(script)
    # Every slot in this fixture has a one-byte displacement.
    stores = [i for i in range(len(body)-3) if body[i] == 0x89
              and body[i+1] & 0xc7 == 0x44 and body[i+2] == 0x24]
    require(len(stores) >= 2, "expected at least two distinct spilled wires")
    first, second = stores[:2]
    require(body[first+3] != body[second+3], "shared spill slot")
    altered = bytearray(body)
    altered[second+3] = body[first+3]
    yield "aliased spill", change_body(script, bytes(altered)), "stNative"
    altered = bytearray(body)
    altered[first+1] ^= 8
    yield "wrong saved register", change_body(script, bytes(altered)), "stNative"


def audit(log, names=REPORTS):
    require(len(log) == len(names), f"unexpected Lean report count {len(log)}")
    for name, item in zip(names, log):
        require(item["severity"] == "information", f"missing proof audit for {name}")
        text = item["data"]
        if text == f"'{name}' does not depend on any axioms":
            continue
        report = re.fullmatch(rf"'{name}' depends on axioms: \[([^\]]+)\]", text)
        require(report and {s.strip() for s in report[1].split(",")} <= ALLOWED,
                f"unexpected proof dependencies in {text}")


def check(lean, work, script, name, expected=None):
    path = work / "Witness.lean"
    path.write_bytes(script.encode())
    result = subprocess.run(
        [lean, *FLAGS, path.name], cwd=work, env=dict(os.environ, LEAN_PATH=str(work)),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8", timeout=180,
    )
    log = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
    errors = [x for x in log if x["severity"] == "error"]
    if name == "clean":
        require(result.returncode == 0 and not errors, result.stdout)
        audit(log)
        print("accepted clean certificate and all four proof audits", flush=True)
        return

    # An interpreter crash, timeout or syntax error must never pass the test.
    require(result.returncode == 1 and len(errors) == 1,
            f"{name} expected one proof failure\n{result.stdout[:1600]}")
    err = errors[0]
    diag = err["data"]
    number = err["pos"]["line"]
    line = script.splitlines()[number - 1]
    if name == "fusion":
        specific = "stOriginal, stTarget" in line and diag.startswith("`grind` failed")
        unaffected = "stExact"
    elif expected == "stNative":
        start = script[:script.index("theorem stNative :")].count("\n") + 1
        end = script[:script.index("theorem stExact :")].count("\n") + 1
        specific = (line.strip() == "rfl" and start < number < end
                    and diag.startswith("Tactic `rfl` failed") and "stFiles.x86" in diag)
        unaffected = "stValid"
    else:
        specific = ("rfl" in line and diag.startswith("Application type mismatch")
                    and re.search(rf"=\s+{re.escape(expected)}\n", diag))
        unaffected = "stValid"
    require(specific, f"{name} failed outside the expected obligation\n{diag[:1600]}")
    audit_item = [x for x in log if x["data"].startswith(f"'{unaffected}' ")]
    audit(audit_item, (unaffected,))
    print(f"rejected {name} change at {expected or 'fusion preservation'}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--lean", default=os.environ.get("SATOR_LEAN", "lean"))
    args = parser.parse_args()
    compiler = args.compiler.resolve(strict=True)
    lean = args.lean
    if any(sep in lean for sep in ("/", "\\")):
        lean = str(Path(lean).resolve(strict=True))
    version = subprocess.check_output([lean, "--version"], encoding="utf8", timeout=30)
    require(version.startswith("Lean (version 4.36.0,"), "expected Lean 4.36.0")
    with tempfile.TemporaryDirectory(prefix="sator-certificate-") as tmp:
        work = Path(tmp)
        (work / "fixture.sator").write_bytes(SOURCE.encode())

        def generate(path, name):
            out = work / f"{name}.lean"
            subprocess.run(
                [compiler, "certificate", path, "--entry", name, "-o", out],
                cwd=work, check=True, timeout=60,
            )
            full = out.read_text(encoding="utf8")
            require(full.count(MARKER) == 1, "expected one certificate boundary")
            return full.split(MARKER)

        first, tail = generate("fixture.sator", "checked")
        fixtures = Path(__file__).resolve().parents[1] / "tests" / "support" / "registers.sator"
        foundation, registers = generate(fixtures, "short")
        require(foundation.startswith(first), "incompatible certificate foundations")
        base, spills = generate(fixtures, "spill")
        require(foundation.startswith(base), "incompatible spill certificate foundation")
        (work / "Foundation.lean").write_bytes(foundation.encode())
        subprocess.run(
            [lean, *FLAGS, "-o", "Foundation.olean", "Foundation.lean"],
            cwd=work, env=dict(os.environ, LEAN_PATH=str(work)), check=True, timeout=240,
        )
        for text, alter in ((tail, mutations), (registers, register_mutations),
                            (spills, spill_mutations)):
            script = "import Foundation\n" + MARKER + text
            check(lean, work, script, "clean")
            for name, changed, expected in alter(script):
                check(lean, work, changed, name, expected)


if __name__ == "__main__":
    main()
