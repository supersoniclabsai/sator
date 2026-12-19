//! Manifest discovery, authority, location and source selection.
mod support;
use std::fs;
use support::{Scratch, SATOR};

#[test]
fn project_source_dependencies_version_and_explicit_override() {
    let t = Scratch::new("manifest");
    fs::create_dir(t.0.join("src")).unwrap();
    fs::create_dir(t.0.join("vendor")).unwrap();
    t.file("main.sator", "def main():U32\n 1\nend\n");
    t.file(
        "src/main.sator",
        "require \"../vendor/lib\"\ndef main():U32\n answer()\nend\n",
    );
    t.file("vendor/lib.sator", "def answer():U32\n 42\nend\n");
    t.file(
        "sator.sator",
        r#"
# Both requires load the same file just once.
require "vendor/lib"
build do
  name "app"
  version "0.1.0"
  emit :object, :wasm
  target :linux_x64
end
"#,
    );
    let report = t.run(SATOR, &["build"], true);
    assert!(report.starts_with(b"app v0.1.0\n"));
    assert!(t.0.join("build/app.o").is_file());
    assert!(t.0.join("build/app.wasm").is_file());
    assert!(!t.0.join("src/build").exists());
    t.run(SATOR, &["build", "sator.sator"], true);
    t.run(SATOR, &["build", "."], true);
    t.run(SATOR, &["check"], true);
    assert_eq!(t.run(SATOR, &["run"], true), b"42\n");
    assert_eq!(t.run(SATOR, &["run", "main.sator"], true), b"1\n");
    t.file("sator.sator", "build do\n source \"main\"\nend");
    assert_eq!(t.run(SATOR, &["run"], true), b"1\n");
}

#[test]
fn only_missing_manifest_permits_fallback() {
    let t = Scratch::new("manifest-fail");
    t.file("main.sator", "def main():U32\n 42\nend\n");
    for src in [
        "",
        "require \"main\"",
        "build do\n source \"sator\"\nend",
        "build do\n version \"0.2\"\nend",
        "build do\n version \"01.2.3\"\nend",
        "build do\n version \"0.2.3.4\"\nend",
        "build do\n version \"0.b.3\"\nend",
        "build do\n source \"absent\"\nend",
        "build do\n source \"../outside\"\nend",
        "build do\nend\ndef main():U32\n 5\nend",
    ] {
        t.file("sator.sator", src);
        t.run(SATOR, &["build"], false);
        t.run(SATOR, &["run"], false);
        assert!(!t.0.join("build").exists());
    }
    t.file("sator.sator", "build do\nend");
    assert_eq!(t.run(SATOR, &["run"], true), b"42\n");
    t.run(SATOR, &["build", "sator.sator", "main.sator"], false);
    t.file(
        "main.sator",
        "build do\n verify\nend\ndef main():U32\n 42\nend",
    );
    t.run(SATOR, &["build"], false);
    t.file("main.sator", "require \"sator\"\ndef main():U32\n 42\nend");
    t.run(SATOR, &["build"], false);
}

#[test]
fn directory_argument_and_manifest_output_location() {
    let t = Scratch::new("manifest-dir");
    fs::create_dir(t.0.join("project")).unwrap();
    t.file(
        "project/sator.sator",
        "build do\n name \"plus\"\n source \"math\"\n entry :add\n emit :ptx\nend",
    );
    t.file("project/math.sator", "def add(a:U32,b:U32):U32\n a+b\nend");
    t.run(SATOR, &["build", "project"], true);
    assert!(t.0.join("project/build/plus.ptx").is_file());
    assert_eq!(
        t.run(SATOR, &["run", "project", "--", "35", "7"], true),
        b"42\n"
    );
}

#[cfg(unix)]
#[test]
fn no_project_escape_or_symlink_fallback() {
    let t = Scratch::new("manifest-symlink");
    fs::create_dir(t.0.join("project")).unwrap();
    t.file("project/main.sator", "def main():U32\n 42\nend");
    let link = t.0.join("project/sator.sator");
    std::os::unix::fs::symlink("../outside.sator", &link).unwrap();
    t.run(SATOR, &["run", "project"], false);
    t.file("outside.sator", "build do\nend");
    t.file("main.sator", "def main():U32\n 1\nend");
    t.run(SATOR, &["run", "project"], false);
    fs::remove_file(link).unwrap();
    t.file("project/sator.sator", "build do\n source \"lib\"\nend");
    std::os::unix::fs::symlink("../main.sator", t.0.join("project/lib.sator")).unwrap();
    t.run(SATOR, &["run", "project"], false);
}
