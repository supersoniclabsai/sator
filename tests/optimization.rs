//! Exercise the actual Cargo entry point and the embedded SATOR compiler.
mod support;
use std::fs;
use support::{Scratch, SATOR};

const OPERA: &str = env!("CARGO_BIN_EXE_opera");

#[test]
fn default_last_flag_and_reproducible_bootstrap() {
    let tmp = Scratch::new("levels");
    let image = |name: &str, options: &[&str]| {
        let mut args = vec!["bootstrap", "--native", "-o", name];
        args.extend(options);
        tmp.run(OPERA, &args, true);
        fs::read(tmp.0.join(name)).unwrap()
    };
    let default = image("default", &[]);
    assert_eq!(default, image("one", &["-O1"]));
    let off = image("off", &["--no-opt"]);
    assert_eq!(off, image("zero", &["-O3", "-O0"]));
    let two = image("two", &["-O2"]);
    let three = image("three", &["--no-opt", "-O3"]);
    assert!(three.starts_with(b"\x7fELF"));
    assert!(off.len() > default.len());
    assert!(default.len() > two.len());
    assert!(two.len() > three.len());
    for (target, magic) in [
        ("macos-arm64", b"\xcf\xfa\xed\xfe".as_slice()),
        ("windows-x64", b"MZ"),
        ("wasm", b"\0asm"),
        ("swift", b"// Emitted by OPERA"),
        ("c", b"/* OPERA word machine"),
    ] {
        tmp.run(
            OPERA,
            &["bootstrap", "--target", target, "-o", target],
            true,
        );
        assert!(fs::read(tmp.0.join(target)).unwrap().starts_with(magic));
    }
    tmp.run(OPERA, &["bootstrap", "--source", "-o", "all.sator"], true);
    let source = fs::read_to_string(tmp.0.join("all.sator")).unwrap();
    assert!(source.contains("kernel def arm_image("));
    tmp.run(OPERA, &["bootstrap", "-O4", "-o", "bad"], false);
    assert!(!tmp.0.join("bad").exists());
}

#[test]
fn project_precedence_and_checked_limits() {
    let tmp = Scratch::new("opt-plan");
    tmp.file("plain.sator", "def main(x:U32):U32\n x*x+1\nend\n");
    for (text, level) in [("false", 0), ("true", 1), ("2", 2), ("3", 3)] {
        let plan =
            format!("build do\n name \"sample\"\n source \"plain.sator\"\n optimize {text}\nend\n");
        tmp.file("sator.sator", &plan);
        let meta = tmp.run(SATOR, &["metadata"], true);
        let value: serde_json::Value = serde_json::from_slice(&meta).unwrap();
        assert_eq!(value["build"]["optimization_level"], level);
        assert_eq!(value["build"]["optimize"], level != 0);
        let path = format!("out-{text}");
        let expected = format!("explicit-{text}");
        let flag = format!("-O{level}");
        let target = ["--target", "linux-x64"];
        let from_project = ["obj", target[0], target[1], "-o", &path];
        let from_file = [
            "obj",
            "plain.sator",
            target[0],
            target[1],
            &flag,
            "-o",
            &expected,
        ];
        tmp.run(OPERA, &from_project, true);
        tmp.run(OPERA, &from_file, true);
        let actual = fs::read(tmp.0.join(path)).unwrap();
        assert_eq!(actual, fs::read(tmp.0.join(expected)).unwrap());
    }
    let override_level = ["obj", "--target", "linux-x64", "-O0", "-o", "cli"];
    tmp.run(OPERA, &override_level, true);
    let actual = fs::read(tmp.0.join("cli")).unwrap();
    assert_eq!(actual, fs::read(tmp.0.join("out-false")).unwrap());
    let invalid = ["build", "plain.sator", "--verified", "-O2", "-o", "bad"];
    tmp.run(OPERA, &invalid, false);
    assert!(!tmp.0.join("bad").exists());
}
