mod support;
use support::{Scratch, SATOR};

const TENET: &str = env!("CARGO_BIN_EXE_tenet");
const SHIFT: &str = include_str!("../examples/shift.sator");
const TRANSFER: &str = include_str!("../examples/transfer.sator");

#[test]
fn checking_and_export_do_not_claim_a_proof() {
    let dir = Scratch::new("checked-layout");
    dir.file("transfer.sator", TRANSFER);
    let check = dir.run(SATOR, &["check", "transfer.sator"], true);
    assert!(String::from_utf8(check).unwrap().contains("unproved"));
    let script = dir.run(TENET, &["lean", "transfer.sator"], true);
    assert!(String::from_utf8(script)
        .unwrap()
        .contains("theorem stProgram"));
    dir.run(SATOR, &["check", "transfer.sator", "--entry", "bad"], false);
    dir.file("scalar.sator", "def main():U32\n 0\nend");
    dir.run(TENET, &["antt", "scalar.sator"], false);
    dir.run(SATOR, &["equiv", "transfer.sator"], false);
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn checked_binary_and_manifest() {
    let dir = Scratch::new("indexed-binary");
    dir.file("sator.sator","build do\n  name \"transfer\"\n  source \"main.sator\"\n  entry :move\n  emit :binary, :proof\nend");
    dir.file("main.sator", TRANSFER);
    dir.run(SATOR, &["build"], true);
    assert!(dir.0.join("build/transfer.lean").is_file());
    let cmd = if cfg!(windows) {
        "./build/transfer.exe"
    } else {
        "./build/transfer"
    };
    assert_eq!(
        dir.run(cmd, &["2", "10,0,20,1", "0", "1", "3"], true),
        b"7,0,23,1\n"
    );
    assert_eq!(
        dir.run(
            cmd,
            &["2", "0,42,18446744073709551615,11", "0", "1", "1"],
            true
        ),
        b"18446744073709551615,42,0,11\n"
    );
    for args in [
        vec!["2", "10,0,20,1", "0", "0", "1"],
        vec!["2", "10,0,20,1", "0", "2", "1"],
        vec!["1", "10,0,20,1", "0", "1", "1"],
        vec!["2", "10,0,20", "0", "1", "1"],
        vec!["2", "10,4294967296,20,1", "0", "1", "1"],
        vec!["2", "10,0,20,1", "0", "1", "18446744073709551616"],
        vec!["0", "", "0", "0", "0"],
        vec!["4294967295", "", "0", "1", "0"],
        vec!["2", "10,0,20,1", "0", "1", "1", "42"],
    ] {
        assert!(dir.run(cmd, &args, false).is_empty());
    }
    dir.file("main.sator", &TRANSFER.replace("requires src != dst", ""));
    dir.run(SATOR, &["build"], false);
    assert_eq!(
        dir.run(cmd, &["2", "10,0,20,1", "0", "1", "3"], true),
        b"7,0,23,1\n"
    );
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn import_and_execute_sweeps() {
    let dir = Scratch::new("indexed-program");
    let (fields, body) = SHIFT.split_once("checked def").unwrap();
    dir.file("schema.sator", fields);
    dir.file(
        "shift.sator",
        &format!("require \"schema\"\nchecked def{body}"),
    );
    dir.run(SATOR, &["build", "shift.sator", "-o", "shift"], true);
    assert_eq!(dir.run("./shift", &["0", "", "", "1"], true), b"\n");
    assert_eq!(
        dir.run("./shift", &["2", "3,4", "7,11,42,17,19,99", "5"], true),
        b"11,15,42,19,26,99\n"
    );
    let mut left = Vec::new();
    let mut right = Vec::new();
    let mut result = Vec::new();
    for i in 0..1025u64 {
        // Mix wrapping and ordinary sums so all 1,025 rows fit in a Windows command line.
        let (x, expected) = if i % 2 == 0 {
            (u64::MAX - i, i + 4)
        } else {
            (i, 3 * i + 5)
        };
        let y = 17 * i;
        left.push((2 * i).to_string());
        right.push(format!("{x},{y},{i}"));
        result.push(format!("{y},{expected},{i}"));
    }
    let actual = dir.run(
        "./shift",
        &["1025", &left.join(","), &right.join(","), "5"],
        true,
    );
    assert_eq!(String::from_utf8(actual).unwrap(), result.join(",") + "\n");
    dir.file(
        "empty.sator",
        "checked def empty(n:U32,x:MutVec(U32,n),y:MutVec(U32,n)):Unit
  writes x[*], y[*]
  ensures forall i in 0...n, x[i] == old(x[i]) + 1
  ensures forall i in 0...n, y[i] == old(y[i]) + 1
  for i in 0...n
    x[i] = x[i] + 1
    y[i] = y[i] + 1
  end
end",
    );
    assert_eq!(
        dir.run(SATOR, &["run", "empty.sator", "--", "0", "", ""], true),
        b"\n\n"
    );
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn invalid_external_contract_cannot_publish_a_binary() {
    let dir = Scratch::new("indexed-reviewed");
    let (head, tail) = TRANSFER.split_once("  requires").unwrap();
    let (law, steps) = tail.split_once("  xs[src].x = ").unwrap();
    let spec = format!(
        "{}  requires{law}end",
        head.replace("checked def", "contract def")
    );
    let source = format!("{head}  xs[src].x = {steps}");
    dir.file("check.sator", &spec);
    dir.file("main.sator", &source);
    dir.run(
        TENET,
        &["prove", "main.sator", "--contract", "check.sator"],
        true,
    );
    dir.file("main.sator", &source.replace(" - amount", " + amount"));
    dir.run(
        SATOR,
        &[
            "build",
            "main.sator",
            "--contract",
            "check.sator",
            "-o",
            "forbidden",
        ],
        false,
    );
    assert!(!dir.0.join("forbidden").exists());
}

#[test]
fn requested_antt_checks_cannot_silently_downgrade() {
    let dir = Scratch::new("indexed-fail-closed");
    dir.file(
        "main.sator",
        &format!("build do\n  emit :binary, :antt\nend\n{SHIFT}"),
    );
    let result = std::process::Command::new(SATOR)
        .current_dir(&dir.0)
        .args(["build", "main.sator"])
        .env_remove("SATOR_ANTT_LIB")
        .output()
        .unwrap();
    assert!(!result.status.success());
    for path in ["build/main", "build/main.exe", "build/main.antt"] {
        assert!(!dir.0.join(path).exists());
    }
}

#[cfg(feature = "antt-tests")]
#[test]
fn one_build_checks_both_proofs_and_embeds_no_checker() {
    let dir = Scratch::new("indexed-two-checkers");
    dir.file(
        "sator.sator",
        "build do\n  name \"batch\"\n  source \"main.sator\"\n  emit :binary, :proof, :antt\nend",
    );
    dir.file("main.sator", SHIFT);
    dir.run(SATOR, &["build"], true);
    let proof = dir.run(TENET, &["antt", "main.sator"], true);
    assert_eq!(
        std::fs::read(dir.0.join("build/batch.antt")).unwrap(),
        proof
    );
    assert!(dir.0.join("build/batch.lean").is_file());
    let out = std::process::Command::new(dir.0.join("build/batch"))
        .args(["1", "9", "1,2,3", "2"])
        .env_clear()
        .output()
        .unwrap();
    assert!(out.status.success());
    assert_eq!(out.stdout, b"2,12,3\n");
}
