//! A project must be usable from its sources with a single build invocation.
mod support;
use std::fs;
use support::{Scratch, SATOR};

#[test]
fn file_local_project_and_default_rebuild() {
    let t = Scratch::new("project");
    fs::create_dir(t.0.join("lib")).unwrap();
    t.file(
        "main.sator",
        r#"# project name and products can stay in this file
require "lib/math"
require "lib/bias.sator"
build do
  name "calc"
  entry :add_bias
  target :linux_x64
  emit :binary, :object, :wasm, :verilog, :ptx, :asm
end
"#,
    );
    t.file(
        "lib/math.sator",
        "require \"bias\"\ndef add_bias(x:U32):U32\n x+bias()\nend\n",
    );
    t.file("lib/bias.sator", "def bias():U32\n 2\nend\n");
    t.run(SATOR, &["build"], true);
    let file = |s: &str| fs::read(t.0.join("build").join(s)).unwrap();
    let before = file("calc");
    assert!(before.starts_with(b"\x7fELF"));
    assert_eq!(&file("calc.o")[16..20], &[1, 0, 62, 0]);
    assert!(file("calc.wasm").starts_with(b"\0asm"));
    assert!(file("calc.v").starts_with(b"module st_add_bias"));
    assert!(file("calc.ptx").starts_with(b".version "));
    assert!(!file("calc.sasm").is_empty());
    assert_eq!(
        t.run(SATOR, &["run", "main.sator", "--", "40"], true),
        b"42\n"
    );
    t.run(SATOR, &["build"], true);
    assert_eq!(file("calc"), before);
    t.file("lib/bias.sator", "def bias():U32\n 3\nend\n");
    t.run(SATOR, &["build"], true);
    assert_ne!(file("calc"), before);
    assert_eq!(
        t.run(SATOR, &["run", "main.sator", "--", "40"], true),
        b"43\n"
    );
    t.file("build/calc.v", "user changes");
    t.run(SATOR, &["build"], false);
    assert_eq!(file("calc.v"), b"user changes");
}

#[test]
fn invalid_plan_or_late_failure_keeps_previous_files() {
    let t = Scratch::new("failure");
    let src = "def main():U32\n 42\nend\n";
    t.file(
        "main.sator",
        &format!("build do\n target :windows_x64\nend\n{src}"),
    );
    t.run(SATOR, &["build"], true);
    let app = t.0.join("build/main.exe");
    let before = fs::read(&app).unwrap();
    assert!(before.starts_with(b"MZ"));
    for bad in [
        "name \"../escape\"",
        "entry :main\n entry :other",
        "emit :binary, :binary",
        "emit :binary, :cuda", // a pure scalar cannot emit tensor CUDA C++
        "emit :object,",
        "emit :bogus",
        "target :broken",
        "gpu :sm_075",
        "gpu :sm_0",
        "gpu :sm_256",
        "gpu :sm_75\n gpu :sm_80",
        "gpu :sm_75 --verbose",
        "run \"anything\"",
        "link \"missing.o\"",
        "contract \"no-such-contract\"",
        "workers 0",
        "bind \"127.0.0.1:8080\"",
    ] {
        t.file(
            "main.sator",
            &format!(
                "build do\n target :windows_x64\n {bad}\nend\n{}",
                src.replace("42", "7")
            ),
        );
        t.run(SATOR, &["build"], false);
        assert_eq!(fs::read(&app).unwrap(), before);
        assert!(!t.0.join("escape.exe").exists());
    }
    t.file("main.sator", "require \"again\"\n");
    t.file("again.sator", "require \"main\"\n");
    t.run(SATOR, &["build"], false);
    t.file(
        "again.sator",
        &format!("build do\n name \"bad\"\nend\n{src}"),
    );
    t.run(SATOR, &["build"], false);
}

#[test]
fn portable_tensor_ptx_needs_no_gpu_toolchain() {
    let t = Scratch::new("ptx");
    t.file("main.sator","build do\n  emit :ptx\n  gpu :sm_75\nend\ndef rel(x: Tensor(F32,1,5)): Tensor(F32,1,5)\n  relu(x)\nend\n");
    t.run(SATOR, &["build"], true);
    let code = fs::read_to_string(t.0.join("build/main.ptx")).unwrap();
    assert!(code.contains(".visible .entry st_tensor_rel("));
    assert!(code.contains("st.global.u32"));
}

#[test]
fn output_without_plan_and_exclusive_explicit_path() {
    let t = Scratch::new("auto");
    t.file("main.sator", "def main():U32\n42\nend\n");
    t.run(SATOR, &["build", "--target", "wasm"], true);
    let expected = fs::read(t.0.join("build/main.wasm")).unwrap();
    t.run(
        SATOR,
        &["build", "--target", "wasm", "-o", "module.wasm"],
        true,
    );
    t.run(
        SATOR,
        &["build", "--target", "wasm", "-o", "module.wasm"],
        false,
    );
    assert_eq!(fs::read(t.0.join("module.wasm")).unwrap(), expected);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn link_local_typed_object_in_header() {
    let t = Scratch::new("link");
    t.file(
        "math.sator",
        "build do\n emit :object\n entry :add\nend\ndef add(a:U32,b:U32):U32\n a+b\nend\n",
    );
    t.run(SATOR, &["build", "math.sator"], true);
    t.file("main.sator","build do\n link \"build/math.o\"\nend\nextern sator add(x:U32,y:U32):U32\ndef main():U32\n add(40,2)\nend\n");
    t.run(SATOR, &["build"], true);
    fs::remove_file(t.0.join("build/math.o")).unwrap();
    assert_eq!(t.run("./build/main", &[], true), b"42\n");
}
