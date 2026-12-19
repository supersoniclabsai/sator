//! Numeric kernel output selection and proof publication.
mod support;

use sator::kernel;
use std::{fs, process::Command};
use support::{Scratch, SATOR};

const TENET: &str = env!("CARGO_BIN_EXE_tenet");
const SIGNED: &str = include_str!("../examples/integers.sator");
const NATURAL: &str = include_str!("../examples/natural.sator");
const WORD: &str = include_str!("../examples/induction.sator");

fn plan(dir: &Scratch, settings: &str) {
    dir.file(
        "sator.sator",
        &format!("build do\n  name \"sample\"\n  source \"main.sator\"\n  {settings}\nend\n"),
    );
}

#[test]
fn kernel_rust_never_substitutes_host_source_for_cuda_or_wasm() {
    let d = Scratch::new("kernel-rust-targets");
    for source in [SIGNED, "kernel def main(x:U32):U32\n return x + 1\nend"] {
        d.file("main.sator", source);
        for target in ["cuda", "wasm"] {
            for input in ["main.sator", "."] {
                let mut args = vec!["rust", input, "--target", target];
                assert!(d.run(SATOR, &args, false).is_empty());
                args.extend(["-o", "output.rs"]);
                assert!(d.run(SATOR, &args, false).is_empty());
                assert!(!d.0.join("output.rs").exists());
            }
            plan(&d, &format!("target :{target}\n  emit :rust"));
            assert!(d.run(SATOR, &["rust"], false).is_empty());
            d.run(SATOR, &["build"], false);
            assert!(!d.0.join("build/sample.rs").exists());
            d.run(SATOR, &["build", "-o", "output.rs"], false);
            assert!(!d.0.join("output.rs").exists());
            fs::remove_file(d.0.join("sator.sator")).unwrap();
        }
    }
}

#[test]
fn wasm_and_host_rust_keep_independent_targets_in_either_order() {
    let d = Scratch::new("kernel-rust-wasm");
    d.file("main.sator", SIGNED);
    let module = kernel::parse(&[("main.sator", SIGNED)]).unwrap();
    let wasm = module.wasm("main").unwrap();
    let rust = module.rust("main").unwrap();
    for products in [":wasm, :rust", ":rust, :wasm"] {
        plan(&d, &format!("emit {products}"));
        d.run(SATOR, &["build"], true);
        assert_eq!(fs::read(d.0.join("build/sample.wasm")).unwrap(), wasm);
        assert_eq!(
            fs::read(d.0.join("build/sample.rs")).unwrap(),
            rust.as_bytes()
        );
    }
    plan(&d, "target :wasm\n  emit :wasm, :rust");
    d.file("main.sator", &SIGNED.replace("2048", "4096"));
    d.run(SATOR, &["build"], false);
    assert_eq!(fs::read(d.0.join("build/sample.wasm")).unwrap(), wasm);
    assert_eq!(
        fs::read(d.0.join("build/sample.rs")).unwrap(),
        rust.as_bytes()
    );
}

#[test]
fn proof_product_requires_a_law_and_an_available_checker() {
    let d = Scratch::new("kernel-missing-proof");
    plan(&d, "emit :proof");
    d.file("main.sator", SIGNED);
    d.run(SATOR, &["build"], false);
    let path = d.0.join("build/sample.lean");
    assert!(!path.exists());
    d.file("main.sator", NATURAL);
    let status = Command::new(SATOR)
        .current_dir(&d.0)
        .env("SATOR_LEAN", d.0.join("missing-lean"))
        .arg("build")
        .output()
        .unwrap();
    assert!(!status.status.success());
    assert!(String::from_utf8_lossy(&status.stderr).contains("Lean 4.36.0 required"));
    assert!(!path.exists());
    d.file("spec.sator", "law test()\n true\nend\n");
    plan(&d, "emit :proof\n  contract \"spec.sator\"");
    d.run(SATOR, &["build"], false);
    assert!(!path.exists());
    d.run(
        SATOR,
        &["build", "main.sator", "--verified", "-o", "bad"],
        false,
    );
    for file in ["bad", "bad.exe"] {
        assert!(!d.0.join(file).exists());
    }
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn checked_induction_publishes_the_reviewed_script_only_after_success() {
    let d = Scratch::new("kernel-proof-checked");
    let proof = d.0.join("build/sample.lean");
    let changed = NATURAL.replace("n * n + offset", "n * n + offset + n");
    d.file("main.sator", &changed);
    plan(&d, "emit :proof");
    // The altered equation is well typed. An inspection request can show
    // its pending obligations, but it cannot pass a checked proof build.
    d.run(TENET, &["lean", "main.sator", "-o", "inspect.lean"], true);
    assert!(d.0.join("inspect.lean").is_file());
    d.run(
        TENET,
        &["lean", "main.sator", "--verified", "-o", "bad.lean"],
        false,
    );
    assert!(!d.0.join("bad.lean").exists());
    d.run(SATOR, &["build"], false);
    assert!(!proof.exists());
    for (source, settings) in [(WORD, "emit :proof"), (NATURAL, "emit :proof, :rust")] {
        d.file("main.sator", source);
        plan(&d, settings);
        d.run(SATOR, &["build"], true);
        let checked = kernel::parse(&[("main.sator", source)])
            .unwrap()
            .induction()
            .unwrap();
        assert_eq!(fs::read(&proof).unwrap(), checked.script().as_bytes());
    }
    let host = d.0.join("build/sample.rs");
    let old = (fs::read(&proof).unwrap(), fs::read(&host).unwrap());
    d.file("main.sator", &changed);
    d.run(SATOR, &["build"], false);
    assert_eq!(fs::read(&proof).unwrap(), old.0);
    assert_eq!(fs::read(&host).unwrap(), old.1);
}
