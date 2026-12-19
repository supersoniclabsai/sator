//! Keep the publication boundary and the external review path independent.
mod support;

use std::{fs, process::Command};
use support::{Scratch, SATOR};

const TENET: &str = env!("CARGO_BIN_EXE_tenet");
const SOURCE: &str = r#"# Arbitrary data in a comment " #eval IO.println "NEVER_ELABORATE" π 🌐
def layer(x:Tensor(F32,3,4),w:Tensor(F32,4,7),b:Tensor(F32,1,7)):Tensor(F32,3,7)
  p = matmul(x,w)
  late = relu(b)
  dead = sub(p,p)
  relu(add(p,late))
end
"#;
const CONFIG: &str = r#"build do
  name "predict"
  source "layer.sator"
  entry :layer
  emit :wasm, :binary, :proof
  verify
end
"#;

#[test]
fn source_is_only_data_and_proof_modes_are_distinct() {
    let d = Scratch::new("tensor-review-data");
    d.file("layer.sator", SOURCE);
    let script = d.run(TENET, &["lean", "layer.sator"], true);
    let text = std::str::from_utf8(&script).unwrap();
    assert!(!text.contains("NEVER_ELABORATE"));
    assert!(!text.contains("layer.sator"));
    assert!(!text.contains("native_decide"));
    assert!(text.contains("theorem stTensorReview"));
    assert!(text.contains("theorem stTensorSource"));
    assert!(text.contains("Sator.TensorReview.binding stTensorSources"));
    assert!(text.contains(".gemm ⟨0,⟨3,4⟩⟩ ⟨12,⟨4,7⟩⟩ (some ⟨47,⟨1,7⟩⟩) true"));
    assert_eq!(script, d.run(TENET, &["certificate", "layer.sator"], true));
    for flags in [
        vec!["--binary64"],
        vec!["--result", "1"],
        vec!["--evidence", "dir"],
        vec!["--no-opt"],
        vec!["--contract", "layer.sator"],
        vec!["--verified"],
        vec!["--steps", "1"],
        vec!["--tensor"],
        vec!["--kernel"],
        vec!["-o", "unexpected"],
    ] {
        let mut args = vec!["verify", "layer.sator", "--tensor", "--wasm", "test.wasm"];
        args.extend(flags);
        d.run(TENET, &args, false);
    }
    d.run(TENET, &["verify", "layer.sator", "--tensor"], false);
    d.run(
        TENET,
        &[
            "verify",
            "layer.sator",
            "--kernel",
            "--tensor",
            "--wasm",
            "test.wasm",
        ],
        false,
    );
    d.run(
        TENET,
        &["prove", "layer.sator", "--contract", "layer.sator"],
        false,
    );
    d.run(
        SATOR,
        &[
            "build",
            "layer.sator",
            "--target",
            "wasm",
            "--no-opt",
            "-o",
            "unexpected",
        ],
        false,
    );
    assert!(!d.0.join("unexpected").exists());
}

#[test]
fn a_missing_checker_never_replaces_runnable_assets() {
    let d = Scratch::new("tensor-review-failed");
    d.file("layer.sator", SOURCE);
    d.file(
        "sator.sator",
        &CONFIG
            .replace("  verify\n", "")
            .replace(":wasm, :binary, :proof", ":wasm"),
    );
    d.run(SATOR, &["build"], true);
    let path = d.0.join("build/predict.wasm");
    let old = fs::read(&path).unwrap();
    d.file("layer.sator", &SOURCE.replace("relu(b)", "add(b,b)"));
    for config in [
        CONFIG.to_owned(),
        CONFIG.replace("  verify\n", ""),
        CONFIG.replace(":binary, :proof", ":certificate"),
    ] {
        d.file("sator.sator", &config);
        let status = Command::new(SATOR)
            .current_dir(&d.0)
            .env("SATOR_LEAN", d.0.join("absent-lean"))
            .arg("build")
            .output()
            .unwrap();
        assert!(!status.status.success());
        let msg = String::from_utf8_lossy(&status.stderr);
        assert!(msg.contains("Lean 4.36.0 required"), "{msg}");
        assert_eq!(fs::read(&path).unwrap(), old);
        for name in [
            "predict",
            "predict.exe",
            "predict.lean",
            "predict.certificate.lean",
        ] {
            assert!(!d.0.join("build").join(name).exists());
        }
    }
}

#[test]
#[ignore = "requires Lean 4.36.0 and rustc"]
fn one_build_checks_the_exact_module_then_review_reads_original_files() {
    let d = Scratch::new("tensor-review-verified");
    d.file("layer.sator", &SOURCE.replace('\n', "\r\n"));
    d.file("sator.sator", CONFIG);
    d.run(SATOR, &["build"], true);
    let app = if cfg!(windows) {
        "./build/predict.exe"
    } else {
        "./build/predict"
    };
    let input = ["1"; 12].join(",");
    let weights = ["1"; 28].join(",");
    let bias = ["1"; 7].join(",");
    assert_eq!(
        d.run(app, &[&input, &weights, &bias], true),
        "5,5,5,5,5,5,5\n".repeat(3).as_bytes()
    );
    let p = d.0.join("build/predict.wasm");
    let data = fs::read(&p).unwrap();
    let script = fs::read_to_string(d.0.join("build/predict.lean")).unwrap();
    let payload = script
        .split("def stTensorFile : List Nat := ")
        .nth(1)
        .unwrap()
        .split("].flatten")
        .next()
        .unwrap();
    let bytes = payload
        .split(|c: char| !c.is_ascii_digit())
        .filter(|s| !s.is_empty())
        .map(|s| s.parse::<u8>().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(bytes, data);
    let args = [
        "verify",
        "layer.sator",
        "--tensor",
        "--entry",
        "layer",
        "--wasm",
        "build/predict.wasm",
    ];
    let result = d.run(TENET, &args, true);
    assert!(String::from_utf8(result)
        .unwrap()
        .contains(&format!("direct Wasm, {} bytes", data.len())));
    let mut changed = data.clone();
    let add = changed
        .windows(2)
        .position(|op| op == [0x94, 0x92])
        .unwrap();
    changed[add + 1] = 0x93; // well-typed f32.sub in place of f32.add
    fs::write(&p, changed).unwrap();
    d.run(TENET, &args, false);
    fs::write(&p, &data).unwrap();
    d.file("layer.sator", &SOURCE.replace("relu(b)", "add(b,b)"));
    d.run(TENET, &args, false);
}
