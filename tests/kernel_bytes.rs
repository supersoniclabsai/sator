//! File input and byte output through both native command paths.
mod support;

use sator::kernel;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use support::{Scratch, SATOR};

fn build(dir: &Scratch, source: &str) -> PathBuf {
    dir.file("main.sator", source);
    let name = format!("kernel{}", std::env::consts::EXE_SUFFIX);
    dir.run(SATOR, &["build", "main.sator", "-o", &name], true);
    dir.0.join(name)
}

fn run(dir: &Scratch, program: &Path, args: &[&str]) -> Output {
    let mut cmd = Command::new(program);
    if program == Path::new(SATOR) {
        cmd.args(["run", "main.sator", "--"]);
    }
    cmd.args(args)
        .current_dir(&dir.0)
        .env("ROTAS_THREADS", "4")
        .output()
        .unwrap()
}

fn check(result: Output, expected: &[u8]) {
    assert!(
        result.status.success() && result.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout.len(), expected.len());
    assert!(result.stdout == expected);
}

fn reject(result: Output, reason: &str) {
    assert!(!result.status.success());
    assert!(result.stdout.is_empty());
    let msg = String::from_utf8(result.stderr).unwrap();
    assert!(msg.contains(reason), "{msg}");
}

#[test]
fn preserve_input_order_and_exact_output_across_byte_and_word_blocks() {
    let dir = Scratch::new("kernel-byte-roundtrip");
    let exe = build(
        &dir,
        "kernel def main(a: Array(U32), seed: U32, b: Array(U32)): Array(U32)
  out = buffer(len(a) + len(b), 0)
  for i in 0...len(a)
    out[i] = a[i] ^ seed
  end
  for i in 0...len(b)
    out[len(a) + i] = b[i]
  end
  return out
end",
    );
    let a = dir.0.join("file one");
    let tail = [0, 255, 128, 10];
    fs::write(dir.0.join("tail"), tail).unwrap();
    let mut args = ["--bytes", "file one", "93", "tail"];
    for n in [0, 1, 32763, 32764, 32765, 32767, 32768, 32769, 65537] {
        let data: Vec<u8> = (0..=255).cycle().take(n).collect();
        fs::write(&a, &data).unwrap();
        let mut expected: Vec<_> = data.iter().map(|x| x ^ 93).collect();
        expected.extend(tail);
        args[0] = "--bytes";
        check(run(&dir, &exe, &args), &expected);
        if n == 32769 {
            let cli = Path::new(SATOR);
            check(run(&dir, cli, &args), &expected);
            check(
                run(
                    &dir,
                    cli,
                    &["--bytes", "-o", "out", "file one", "93", "tail"],
                ),
                &[],
            );
            assert!(fs::read(dir.0.join("out")).unwrap() == expected);
            reject(
                run(
                    &dir,
                    &exe,
                    &["--bytes", "-o", "tail", "file one", "93", "tail"],
                ),
                "cannot create new",
            );
            assert_eq!(fs::read(dir.0.join("tail")).unwrap(), tail);
        }
        let raw: Vec<_> = expected
            .iter()
            .flat_map(|&x| u32::from(x).to_le_bytes())
            .collect();
        args[0] = "--raw";
        check(run(&dir, &exe, &args), &raw);
        if n == 1 {
            check(run(&dir, Path::new(SATOR), &args), &raw);
        }
    }
}

#[test]
fn byte_errors_publish_nothing_and_never_replace_an_existing_name() {
    let dir = Scratch::new("kernel-byte-errors");
    let exe = build(
        &dir,
        "kernel def main(n: U32, last: U32): Array(U32)
  out = buffer(n, 42)
  if n > 0
    out[n-1] = last
  end
  return out
end",
    );
    let target = dir.0.join("result");
    for (n, last, reason) in [
        ("0", "0", "empty byte result"),
        ("1", "4294967295", "outside byte range"),
        ("32769", "256", "outside byte range"),
    ] {
        reject(run(&dir, &exe, &["--bytes", n, last]), reason);
        reject(
            run(&dir, &exe, &["--bytes", "-o", "result", n, last]),
            reason,
        );
        assert!(!target.exists());
    }
    reject(
        run(
            &dir,
            Path::new(SATOR),
            &["--bytes", "-o", "result", "32769", "256"],
        ),
        "outside byte range",
    );
    reject(
        run(&dir, &exe, &["--bytes", "-o"]),
        "missing byte output path",
    );
    reject(
        run(&dir, &exe, &["--bytes", "1", "7", "-o", "result"]),
        "extra kernel input",
    );
    assert!(!target.exists());
    check(run(&dir, &exe, &["--raw", "0", "0"]), &[]);
    check(run(&dir, &exe, &["--raw", "1", "256"]), &[0, 1, 0, 0]);
    check(
        run(&dir, &exe, &["--bytes", "-o", "result", "2", "255"]),
        &[],
    );
    for program in [exe.as_path(), Path::new(SATOR)] {
        reject(
            run(&dir, program, &["--bytes", "-o", "result", "1", "0"]),
            "cannot create new",
        );
        assert_eq!(fs::read(&target).unwrap(), [42, 255]);
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::{symlink, PermissionsExt};
        assert_eq!(target.metadata().unwrap().permissions().mode() & 0o077, 0);
        symlink("missing", dir.0.join("link")).unwrap();
        reject(
            run(&dir, &exe, &["--bytes", "-o", "link", "1", "9"]),
            "cannot create new",
        );
        assert!(!dir.0.join("missing").exists());
    }
}

#[test]
fn only_one_writer_can_create_the_same_destination() {
    let dir = Scratch::new("kernel-byte-creation");
    let exe = build(
        &dir,
        "kernel def main(value: U32): Array(U32)\nreturn buffer(65539, value)\nend",
    );
    let attempts = std::thread::scope(|scope| {
        let publish = |value: &'static str| {
            let exe = &exe;
            let dir = &dir;
            scope.spawn(move || run(dir, exe, &["--bytes", "-o", "out", value]))
        };
        let a = publish("12");
        let b = publish("34");
        [a.join().unwrap(), b.join().unwrap()]
    });
    let mut winners = 0;
    for (result, byte) in attempts.into_iter().zip([12, 34]) {
        if result.status.success() {
            check(result, &[]);
            assert!(fs::read(dir.0.join("out")).unwrap() == vec![byte; 65539]);
            winners += 1;
        } else {
            reject(result, "cannot create new");
        }
    }
    assert_eq!(winners, 1);
}

#[test]
fn bound_each_file_and_validate_finite_indices_after_reading_later_inputs() {
    let dir = Scratch::new("kernel-file-bounds");
    let exe = build(
        &dir,
        "kernel def main(i: Fin(len(data)), data: Array(U32)): U32
  return len(data) + data[i]
end",
    );
    let path = dir.0.join("input");
    reject(run(&dir, &exe, &["0", "."]), "regular file");
    reject(run(&dir, &exe, &["0", "input"]), "kernel input");
    fs::write(&path, [0, 254, 11]).unwrap();
    check(run(&dir, &exe, &["1", "input"]), b"257\n");
    reject(run(&dir, &exe, &["3", "input"]), "outside Fin bound");
    let f = fs::File::create(&path).unwrap();
    reject(run(&dir, &exe, &["0", "input"]), "outside Fin bound");
    f.set_len(32 * 1024 * 1024).unwrap();
    check(run(&dir, &exe, &["33554431", "input"]), b"33554432\n");
    f.set_len(32 * 1024 * 1024 + 1).unwrap();
    reject(run(&dir, &exe, &["0", "input"]), "exceeds 32 MiB");
}

#[test]
fn admit_only_plain_unsigned_word_arrays_for_file_input_and_byte_output() {
    for ty in [
        "Array(I32)",
        "Array(Array(U32))",
        "Vec(U32, 2)",
        "MutVec(U32, 1)",
    ] {
        let source = format!("kernel def main(a: {ty}): U32\nreturn 1\nend");
        let m = kernel::parse(&[("rejected.sator", &source)]).unwrap();
        assert!(m.rust("main").unwrap_err().contains("plain Array(U32)"));
    }
    for ty in ["Vec(U32, 1)", "Array(U64)", "Array(I32)", "Array(I64)"] {
        let source = format!("kernel def main(): {ty}\nreturn buffer(1, 0)\nend");
        let m = kernel::parse(&[("words.sator", &source)]).unwrap();
        let emitted = m.rust("main").unwrap();
        assert!(emitted.contains("requires --raw"));
        assert!(!emitted.contains("--bytes"));
    }
}
