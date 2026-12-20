//! Build the trusted stage-zero library once per change to the bundled
//! compiler. No runtime dependency on Python, Node, rustc or a prebuilt seed.
#![allow(dead_code, unused_imports)]

use std::env;
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};

mod hir {
    type Result<T> = std::result::Result<T, String>;
    pub mod lex;
}
mod emit {
    pub(crate) mod encoding;
    pub(crate) use encoding as wasm;
}
mod kernel;
#[path = "tenet/request.rs"]
mod tenet;

fn files(dir: &str, extension: &str) -> Vec<PathBuf> {
    let mut paths: Vec<_> = fs::read_dir(dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == extension))
        .collect();
    paths.sort();
    paths
}

fn template(name: &str, path: &Path) -> String {
    let bytes = fs::read(path).unwrap();
    assert!(!bytes.contains(&0), "NUL in {}", path.display());
    let mut result = format!("kernel def {name}(out: Mut(U32)): Unit\n");
    for chunk in bytes.chunks(12) {
        let call = ["text", "pair", "triple"][(chunk.len() - 1) / 4];
        write!(result, "  {call}(out").unwrap();
        for word in chunk.chunks(4) {
            if word
                .iter()
                .all(|&c| (32..=126).contains(&c) && c != b'"' && c != b'\\')
            {
                write!(result, ", \"{}\"", std::str::from_utf8(word).unwrap()).unwrap();
            } else {
                result.push_str(", 0x");
                for byte in word {
                    write!(result, "{byte:02x}").unwrap();
                }
            }
        }
        result.push_str(")\n");
    }
    result.push_str("end\n");
    result
}

// Keep byte order, renames, template packing and separators identical to
// tools/assemble_opera.py. tools/check_native.py compares both assemblies.
fn assemble() -> String {
    let mut parts = Vec::new();
    let mut templates = Vec::new();
    for line in include_str!("../opera/modules").lines() {
        let mut fields = line.split('#').next().unwrap().split_whitespace();
        let Some(profile) = fields.next() else {
            continue;
        };
        let name = fields.next().unwrap();
        if matches!(profile, "template" | "runtime") {
            let path = Path::new("opera").join(fields.next().unwrap());
            assert!(fields.next().is_none());
            if profile == "runtime" {
                templates.push(fs::read_to_string(&path).unwrap());
            }
            templates.push(template(name, &path));
            continue;
        }
        assert!(matches!(profile, "core" | "device"));
        let mut source = fs::read_to_string(format!("opera/{name}.sator")).unwrap();
        for pair in fields {
            let (old, new) = pair.split_once('=').unwrap();
            if old == "compile" {
                assert_eq!(source.matches("compile(").count(), 1);
                assert!(source.contains("kernel def compile("));
            }
            source = source.replace(&format!("{old}("), &format!("{new}("));
        }
        parts.push(source);
    }
    for path in files("opera/native", "sator") {
        parts.push(fs::read_to_string(path).unwrap());
    }
    parts.extend(templates);
    parts.join("\n")
}

fn main() {
    println!("cargo:rerun-if-changed=opera");
    println!("cargo:rerun-if-changed=src/bootstrap.rs");
    println!("cargo:rerun-if-changed=src/kernel.rs");
    println!("cargo:rerun-if-changed=src/kernel");
    println!("cargo:rerun-if-changed=src/hir/lex.rs");
    println!("cargo:rerun-if-changed=src/emit/encoding.rs");
    println!("cargo:rerun-if-changed=src/tenet/request.rs");
    let dir = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let source = assemble();
    fs::write(dir.join("opera.sator"), &source).unwrap();
    let module = kernel::parse(&[("opera.sator", source.as_str())]).expect("bundled OPERA");
    let library = module.compiler_library().expect("OPERA array ABI");
    fs::write(dir.join("opera.rs"), library).unwrap();
}
