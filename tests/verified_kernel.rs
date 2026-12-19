//! Synthetic inputs for native kernel observations.
mod support;

use std::process::Command;
use support::{Scratch, SATOR};

const PURE: &str = "kernel def main(x: U32, flag: Bool): U32
  y = inc(x)
  if flag && x < y
    return y
  else
    return x
  end
end
kernel def inc(x: U32): U32
  return x + 1
end
";

#[test]
#[ignore = "requires Lean 4.36.0"]
fn native_word_is_checked_before_publication() {
    let dir = Scratch::new("native-observation");
    dir.file("main.sator", PURE);
    dir.file(
        "spec.sator",
        "law monotone(x: U32, flag: Bool)\n main(x, flag) >= x\nend",
    );
    let args = [
        "run",
        "main.sator",
        "--verified",
        "--contract",
        "spec.sator",
        "--",
        "41",
        "1",
    ];
    assert_eq!(dir.run(SATOR, &args, true), b"42\n");

    // The invocation still returns 42 but the universal contract is false.
    dir.file(
        "spec.sator",
        "law strict(x: U32, flag: Bool)\n main(x, flag) > x\nend",
    );
    let r = Command::new(SATOR)
        .args(args)
        .current_dir(&dir.0)
        .output()
        .unwrap();
    assert!(!r.status.success());
    assert!(r.stdout.is_empty());
    let err = String::from_utf8(r.stderr).unwrap();
    assert!(err.contains("kernel replay failed"), "{err}");
}

#[test]
fn unsupported_kernels_do_not_fall_back_to_unchecked_execution() {
    let dir = Scratch::new("unsupported-observation");
    dir.file("main.sator", PURE);
    dir.run(
        SATOR,
        &["run", "main.sator", "--verified", "--", "41", "1"],
        false,
    );
    dir.file("spec.sator", "law reflexive(x: U32)\n x == x\nend");
    for source in [
        "kernel def main(x: F64): F64\n return x\nend",
        "kernel def main(x: U32): U32\n x = x + 1\n return x\nend",
    ] {
        dir.file("main.sator", source);
        let args = ["run", "main.sator", "--contract", "spec.sator", "--", "41"];
        assert!(dir.run(SATOR, &args, false).is_empty());
    }
}
