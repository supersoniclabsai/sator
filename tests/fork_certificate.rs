mod support;
use support::{Scratch, SATOR};

const SRC: &str = include_str!("../examples/recursive_net.sator");
const TENET: &str = env!("CARGO_BIN_EXE_tenet");
const DEPENDENT: &str = "net def main(x:U32):U32
  step(step(x))
end
net def step(x:U32):U32
  x + 1
end";

#[test]
fn dependent_calls_keep_the_fifo_and_cannot_publish_a_verified_fork() {
    let d = Scratch::new("serial-fork");
    d.file("main.sator", DEPENDENT);
    assert_eq!(
        d.run(SATOR, &["run", "main.sator", "--", "10"], true),
        b"12\n"
    );
    assert_eq!(
        d.run(SATOR, &["rust", "main.sator"], true),
        d.run(SATOR, &["rust", "main.sator", "--no-opt"], true)
    );
    for args in [
        vec!["build", "main.sator", "--verified", "-o", "bad"],
        vec!["ptx", "main.sator", "-o", "bad.ptx"],
        vec!["lean", "main.sator", "-o", "bad.lean"],
    ] {
        d.run(SATOR, &args, false);
    }
    for name in ["bad", "bad.ptx", "bad.lean"] {
        assert!(!d.0.join(name).exists());
    }
    d.file("tree.sator", SRC);
    for opt in ["--no-opt", "--stats"] {
        d.run(
            SATOR,
            &["run", "tree.sator", "--verified", opt, "--", "4", "1"],
            false,
        );
    }
    d.run(
        SATOR,
        &[
            "build",
            "tree.sator",
            "--steps",
            "8192",
            "--verified",
            "-o",
            "bad",
        ],
        false,
    );
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn one_project_checks_the_cpu_and_ptx_schedule_and_emits_lean() {
    let d = Scratch::new("checked-fork");
    d.file("sator.sator","build do\n  name \"branch\"\n  source \"tree.sator\"\n  verify\n  emit :binary, :ptx, :proof\nend");
    d.file("tree.sator", SRC);
    d.run(SATOR, &["build"], true);
    let exe = if cfg!(windows) {
        "./build/branch.exe"
    } else {
        "./build/branch"
    };
    let r = d.run(
        SATOR,
        &["run", "tree.sator", "--no-opt", "--", "8", "7"],
        true,
    );
    assert_eq!(d.run(exe, &["8", "7"], true), r);
    assert_eq!(
        d.run(
            SATOR,
            &["run", "tree.sator", "--verified", "--", "8", "7"],
            true
        ),
        r
    );
    let proof = std::fs::read_to_string(d.0.join("build/branch.lean")).unwrap();
    assert!(proof.contains("theorem stSchedule"));
    let ptx = std::fs::read_to_string(d.0.join("build/branch.ptx")).unwrap();
    assert_eq!(ptx.matches(".visible .entry").count(), 3);
    d.run(SATOR, &["asm", "tree.sator", "-o", "tree.sasm"], true);
    let reply = d.run(TENET, &["prove", "tree.sasm"], true);
    assert!(String::from_utf8(reply)
        .unwrap()
        .contains("fork independence"));
    assert_eq!(d.run(TENET, &["lean", "tree.sasm"], true), proof.as_bytes());
    d.file("tree.sator", DEPENDENT);
    d.run(SATOR, &["build"], false);
    assert_eq!(d.run(exe, &["8", "7"], true), r);
}
