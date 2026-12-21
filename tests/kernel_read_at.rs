mod support;

use sator::kernel;
use std::{fs, process::Command};
use support::{Scratch, SATOR};

fn build(dir: &Scratch, source: &str) -> Command {
    dir.file("main.sator", source);
    let name = format!("window{}", std::env::consts::EXE_SUFFIX);
    dir.run(SATOR, &["build", "main.sator", "-o", &name], true);
    let mut cmd = Command::new(dir.0.join(name));
    cmd.current_dir(&dir.0).env("ROTAS_THREADS", "4");
    cmd
}

#[test]
fn exact_windows_and_failures_before_publication() {
    let dir = Scratch::new("exact-window");
    let source = "kernel def main(f: File, off: U64, n: U32): Array(U8)
  return File.read_at(f, off, n)
end";
    let file = dir.0.join("large input");
    fs::write(&file, [7, 128, 255, 0, 9]).unwrap();
    fs::OpenOptions::new()
        .write(true)
        .open(file)
        .unwrap()
        .set_len(33554433)
        .unwrap();
    let exe = build(&dir, source);
    let run = |args: &[&str]| {
        Command::new(exe.get_program())
            .current_dir(&dir.0)
            .args(args)
            .output()
            .unwrap()
    };
    for (off, n, expected) in [
        ("1", "3", &[128, 255, 0][..]),
        ("33554432", "1", &[0]),
        ("33554433", "0", &[]),
    ] {
        let out = run(&["--raw", "large input", off, n]);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, expected);
    }
    for (name, off, n, reason) in [
        ("large input", "33554432", "2", "outside file"),
        ("large input", "33554434", "0", "outside file"),
        ("large input", "18446744073709551615", "2", "outside file"),
        ("large input", "0", "33554433", "exceeds 32 MiB"),
        (".", "0", "1", "regular file"),
        ("missing", "0", "1", "inspect kernel input"),
    ] {
        let out = run(&["--bytes", "-o", "result", name, off, n]);
        assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(reason),
            "{out:?}"
        );
        assert!(!dir.0.join("result").exists());
    }
}

#[test]
fn packed_inputs_buffers_and_parallel_reads() {
    let dir = Scratch::new("packed-input");
    let source = "kernel def at(i: U32, f: File): U8
  part = File.read_at(f, 255 - i, 1)
  return part[0]
end
kernel def main(f: File, bytes: Array(U8)): Array(U8)
  rev = par_map(256, at, f)
  out = buffer(len(bytes), U8(0))
  for i in 0...len(bytes)
    out[i] = U8(U32(bytes[i]) ^ U32(rev[i]))
  end
  return out
end";
    let emitted = kernel::parse(&[("bytes.sator", source)])
        .unwrap()
        .rust("main")
        .unwrap();
    assert!(emitted.contains("Vec<u8>") && emitted.contains("&[u8]"));
    fs::write(dir.0.join("input"), (0..=255).collect::<Vec<u8>>()).unwrap();
    let out = build(&dir, source)
        .args(["--bytes", "input", "input"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, vec![255; 256]);
}

#[test]
fn reject_invalid_types() {
    for body in [
        "main(f: File): File\nreturn f",
        "main(f: Array(File)): U32\nreturn 0",
        "main(f: Array(U8)): Array(U8)\nreturn File.read_at(f, 0, 1)",
        "main(f: File): Array(U8)\nreturn File.read_at(f, 0.0, 1)",
        "main(f: File): Array(U8)\nreturn File.read_at(f, 0, true)",
        "main(f: File): Array(U32)\nreturn File.read_at(f, 0, 1)",
    ] {
        let src = format!("kernel def {body}\nend");
        assert!(kernel::parse(&[("bad.sator", &src)]).is_err(), "{src}");
    }
}

#[test]
fn run_with_byte_mutation_and_a_new_destination() {
    let dir = Scratch::new("window-cli");
    dir.file(
        "main.sator",
        "kernel def change(dst: Mut(U8), v: U8): Unit
  dst[0] = U8(U32(v) + 1)
end
kernel def main(f: File, v: U8): Array(U8)
  part = File.read_at(f, 1, 2)
  change(part, v)
  return part
end",
    );
    fs::write(dir.0.join("input"), [12, 23, 34]).unwrap();
    dir.run(
        SATOR,
        &[
            "run",
            "main.sator",
            "--",
            "--bytes",
            "-o",
            "result",
            "input",
            "255",
        ],
        true,
    );
    assert_eq!(fs::read(dir.0.join("result")).unwrap(), [0, 34]);
}

#[test]
fn file_parameters_are_shared_borrows() {
    let src = "kernel def main(a: File, b: File): U32
  swap(a, b)
  return 0
end";
    assert!(kernel::parse(&[("swap.sator", src)]).is_err());
}
