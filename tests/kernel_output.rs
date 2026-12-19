//! Compare the exact bytes of native word arrays with and without the CLI.
mod support;

use sator::kernel;
use std::path::PathBuf;
use std::process::{Command, Output};
use support::{Scratch, SATOR};

fn build(dir: &Scratch, source: &str) -> PathBuf {
    dir.file("main.sator", source);
    let name = format!("words{}", std::env::consts::EXE_SUFFIX);
    dir.run(SATOR, &["build", "main.sator", "-o", &name], true);
    dir.0.join(name)
}

fn run(dir: &Scratch, cmd: &mut Command, args: &[&str], threads: &str) -> Output {
    cmd.current_dir(&dir.0)
        .args(args)
        .env("ROTAS_THREADS", threads)
        .output()
        .unwrap()
}

fn cli() -> Command {
    let mut cmd = Command::new(SATOR);
    cmd.args(["run", "main.sator", "--"]);
    cmd
}

fn check(result: Output, expected: &[u8]) {
    assert!(
        result.status.success() && result.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout.len(), expected.len());
    if let Some(i) = result.stdout.iter().zip(expected).position(|(a, b)| a != b) {
        panic!(
            "byte {i} was {}, expected {}",
            result.stdout[i], expected[i]
        );
    }
}

fn reject(result: Output, reason: &str) {
    assert!(!result.status.success());
    assert!(result.stdout.is_empty());
    let error = String::from_utf8(result.stderr).unwrap();
    assert!(error.contains(reason), "{error}");
}

fn words(bits: u32, indexed: bool) {
    let dir = Scratch::new(&format!("words-{bits}-{indexed}"));
    let ty = if indexed {
        format!("Vec(U{bits}, n)")
    } else {
        format!("Array(U{bits})")
    };
    let expression = if bits == 32 {
        "(i * 0x9e3779b9) ^ seed"
    } else {
        "(U64(i) * 0x9e3779b97f4a7c15) ^ seed"
    };
    let source = format!(
        "kernel def sample(i: U32, seed: U{bits}): U{bits}
  return {expression}
end
kernel def main(n: U32, seed: U{bits}): {ty}
  return par_map(n, sample, seed)
end"
    );
    let exe = build(&dir, &source);
    let block = 32768 / (bits / 8);
    let seed = if bits == 32 {
        0x0a00_ff80
    } else {
        0x0a00_aa55_ff00_8080u64
    };
    for n in [0, 1, block - 1, block, block + 1, 2 * block + 13, 65_539] {
        let expected: Vec<u8> = if bits == 32 {
            (0..n)
                .flat_map(|i| (i.wrapping_mul(0x9e37_79b9) ^ seed as u32).to_le_bytes())
                .collect()
        } else {
            (0..n)
                .flat_map(|i| {
                    (u64::from(i).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ seed).to_le_bytes()
                })
                .collect()
        };
        let args = ["--raw", &n.to_string(), &seed.to_string()];
        for threads in ["1", "4"] {
            check(
                run(&dir, &mut Command::new(&exe), &args, threads),
                &expected,
            );
        }
        // The CLI recompiles on each call. Cover an empty stream and a short
        // tail for arrays, a lone word ending in LF and a large map for Vec.
        if (!indexed && (n == 0 || n == block + 1)) || (indexed && (n == 1 || n == 65_539)) {
            check(run(&dir, &mut cli(), &args, "4"), &expected);
        }
    }
}

#[test]
fn u32_arrays_and_indexed_vectors_preserve_every_byte() {
    words(32, false);
    words(32, true);
}

#[test]
fn u64_arrays_and_indexed_vectors_preserve_every_byte() {
    words(64, false);
    words(64, true);
}

#[test]
fn check_mode_arguments_and_index_bounds_before_publishing() {
    let dir = Scratch::new("bounded-words");
    let exe = build(
        &dir,
        "kernel def main(n: U32, i: Fin(n), value: U64, flag: Bool): Vec(U64, n)
  data = buffer(n, 0u64)
  data[i] = select(flag, value, 0u64)
  return data
end",
    );
    let valid = ["--raw", "2", "0", "18446744073709551615", "1"];
    let expected = [u64::MAX.to_le_bytes(), [0; 8]].concat();
    check(run(&dir, &mut Command::new(&exe), &valid, "1"), &expected);
    check(run(&dir, &mut cli(), &valid, "4"), &expected);
    for (args, error) in [
        (&[][..], "missing kernel input"),
        (&["2", "0", "3", "1"], "word array result requires --raw"),
        (&["--raw", "2", "0", "3"], "missing kernel input"),
        (&["--raw", "2", "0", "3", "1", "4"], "extra kernel input"),
        (&["--raw", "2", "0", "3", "2"], "expected 0 or 1"),
        (&["--raw", "-1", "0", "3", "1"], "invalid U32"),
        (&["--raw", "2", "4294967296", "3", "1"], "invalid U32"),
        (
            &["--raw", "2", "0", "18446744073709551616", "1"],
            "invalid U64",
        ),
        (&["--raw", "0", "0", "3", "1"], "input outside Fin bound"),
        (&["--raw", "2", "2", "3", "1"], "input outside Fin bound"),
        (
            &["--raw", "2", "4294967295", "3", "1"],
            "input outside Fin bound",
        ),
    ] {
        reject(run(&dir, &mut Command::new(&exe), args, "1"), error);
    }
    reject(
        run(&dir, &mut Command::new(&exe), &valid, "0"),
        "ROTAS_THREADS",
    );
    reject(
        run(&dir, &mut cli(), &["2", "0", "3", "1"], "1"),
        "requires --raw",
    );
}

#[test]
fn reject_unrepresented_result_types_and_non_scalar_inputs_during_emission() {
    for (ty, init) in [
        ("Bool", "true"),
        ("F32", "1.0"),
        ("F64", "1.0f64"),
        ("Tuple(U32,U64)", "pack(1, 2u64)"),
    ] {
        let source = format!("kernel def main(): Array({ty})\nreturn buffer(2, {init})\nend");
        let m = kernel::parse(&[("bad.sator", &source)]).unwrap();
        assert!(m
            .rust("main")
            .unwrap_err()
            .contains("kernel entry must return"));
    }
    let source = "kernel def main(a: Array(U32)): Array(U32)\nreturn buffer(2, a[0])\nend";
    let m = kernel::parse(&[("input.sator", source)]).unwrap();
    assert!(m
        .rust("main")
        .unwrap_err()
        .contains("expects scalar parameters"));
}

#[test]
fn scalar_results_still_use_decimal_text_and_one_newline() {
    let dir = Scratch::new("scalar-after-words");
    let exe = build(&dir, "kernel def main(): U64\nreturn 4294967296u64\nend");
    check(run(&dir, &mut Command::new(exe), &[], "1"), b"4294967296\n");
    check(run(&dir, &mut cli(), &[], "1"), b"4294967296\n");
}
