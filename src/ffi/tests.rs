use super::*;
use crate::hir;

fn library(s: &str) -> Result<Library, String> {
    emit(&[("lib.sator", s)])
}

#[test]
fn foreign_and_proof_inputs_are_disjoint() {
    let code = "extern rust fetch():U32\ndef check():U32\nfetch()\nend";
    assert!(hir::parse(&[("lib.sator", code)]).is_err());
    assert!(hir::parse_contract(
        &[("lib.sator", code)],
        &[("law.sator", "law p()\ntrue\nend")]
    )
    .is_err());
    assert!(library("def f():U32\n0\nend\nlaw ok()\nf() == 0\nend").is_err());
    assert!(library("extern c unused():Bool").is_err());
    assert!(library("extern c f(x:Bool):U32\ndef g():U32\nf(0)\nend").is_err());
    assert!(library("extern c f():U32\ndef f():U32\n0\nend").is_err());
    assert!(library("def f():U32\ng()\nend\ndef g():U32\nf()\nend").is_err());
    assert!(library("extern unknown f():U32\ndef g():U32\n0\nend").is_err());
    assert!(library("def f(x:U8):U8\nx\nend").is_err());
    assert!(library("def f(x:U32):U32\nU32(U8(x))\nend").is_err());
    assert!(library("def f(x:U32):U32\nx >> 1\nend").is_err());
}

#[test]
fn linkage_names_are_controlled() {
    for invalid in [
        "_hidden",
        "has__reserved",
        "extern",
        "int",
        "uint32_t",
        "UINT_MAX",
        "st_x",
        "stv_0",
        "main",
        "sizeof",
        "malloc",
        "system",
        "memset",
        "printf",
        "fputs",
        "strdup",
        "x);abort(",
        "name_longer_than_the_portable_limit",
    ] {
        let code = format!("extern c {invalid}():U32\ndef x():U32\n0\nend");
        assert!(library(&code).is_err(), "{invalid}");
    }
    let lib = library("def int(v:U32):U32 # nothing copied\nv\nend").unwrap();
    assert!(lib.header.contains("st_int("));
    assert!(lib.rust.contains("pub fn st_int("));
    assert!(!lib.c.contains("nothing copied"));
}

#[cfg(target_os = "linux")]
mod native {
    use super::*;
    use std::{fs, path::PathBuf, process::Command, time::SystemTime};

    const SOURCE: &str = "extern c record(value: U32): U32
extern c rawbit(): Bool
extern c audit(): U32
extern rust mix(a: U32, b: U32): U32

def run(first: Bool, second: Bool): U32
  before = record(1)
  y = if first
    if second
      mix(record(2), record(3))
    else
      record(4)
    end
  else
    if second
      before
    else
      record(5)
    end
  end
  after = record(6)
  y
end

def observed(): U32
  audit()
end

def canonical(x: Bool): Bool
  x
end

def probe(): Bool
  rawbit()
end

def arithmetic(a: U32, b: U32): U32
  (a - b) * 3 + b
end

def nested(yes: Bool, x: U32, y: U32): U32
  if yes
    if yes
      x
    else
      y
    end
  else
    y
  end
end";

    const HOST_C: &str = r#"#include <stdint.h>
static uint32_t history;
uint32_t record(uint32_t v) { history = history * 10u + v; return v; }
uint32_t audit(void) { uint32_t v = history; history = 0; return v; }
uint32_t rawbit(void) { return UINT32_MAX; }
"#;
    const HOST_RS: &str = r#"#![no_std]
#[unsafe(no_mangle)]
pub extern "C" fn mix(a: u32, b: u32) -> u32 {
    a.wrapping_mul(10).wrapping_add(b)
}
"#;
    const C_CALLER: &str = r#"#include "api.h"
#include <assert.h>
int main(void) {
    assert(st_run(1,1)==23u && st_observed()==1236u);
    assert(st_run(19,0)==4u && st_observed()==146u);
    assert(st_run(0,1)==1u && st_observed()==16u);
    assert(st_run(0,0)==5u && st_observed()==156u);
    assert(st_canonical(UINT32_MAX)==1 && st_probe()==1);
    assert(st_arithmetic(0,1)==UINT32_MAX-1);
    assert(st_nested(0,99,100)==100 && st_nested(17,99,100)==99);
    return 0;
}
"#;
    const RUST_CALLER: &str = r#"include!("api.rs");
fn main() {
    unsafe {
        assert_eq!(st_run(1, 1), 23);
        assert_eq!(st_observed(), 1236);
        assert_eq!(st_run(0, 0), 5);
        assert_eq!(st_observed(), 156);
        assert_eq!(st_probe(), 1);
        assert_eq!(st_canonical(123), 1);
        assert_eq!(st_canonical(0), 0);
        assert_eq!(st_arithmetic(0, 1), u32::MAX - 1);
    }
}
"#;

    struct Work(PathBuf);

    impl Drop for Work {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    impl Work {
        fn run(&self, program: &str, args: &[&str]) -> String {
            let output = Command::new(program)
                .args(args)
                .current_dir(&self.0)
                .env("LD_LIBRARY_PATH", &self.0)
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{program} {args:?} failed: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            String::from_utf8_lossy(&output.stdout).into_owned()
        }
    }

    #[test]
    fn dynamic_library_preserves_order_and_only_selected_effects() {
        let t = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!("sator-ffi-{}-{t}", std::process::id()));
        fs::create_dir(&path).unwrap();
        let work = Work(path);
        let lib = library(SOURCE).unwrap();
        for (name, data) in [
            ("api.c", lib.c.as_str()),
            ("api.h", &lib.header),
            ("api.rs", &lib.rust),
            ("host.c", HOST_C),
            ("host.rs", HOST_RS),
            ("caller.c", C_CALLER),
            ("caller.rs", RUST_CALLER),
        ] {
            fs::write(work.0.join(name), data).unwrap();
        }
        work.run(
            "rustc",
            &[
                "--edition=2021",
                "--crate-type=lib",
                "--emit=obj",
                "-Cpanic=abort",
                "-Crelocation-model=pic",
                "-O",
                "host.rs",
                "-o",
                "host.o",
            ],
        );
        work.run(
            "cc",
            &[
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-O3",
                "-fPIC",
                "-fvisibility=hidden",
                "-shared",
                "-Wl,-z,defs",
                "api.c",
                "host.c",
                "host.o",
                "-o",
                "libst.so",
            ],
        );
        work.run(
            "cc",
            &[
                "-std=c11", "-Wall", "-Wextra", "-Werror", "caller.c", "-L.", "-lst", "-o",
                "cclient",
            ],
        );
        work.run("./cclient", &[]);
        work.run(
            "rustc",
            &[
                "--edition=2024",
                "caller.rs",
                "-Lnative=.",
                "-lst",
                "-o",
                "rsclient",
            ],
        );
        work.run("./rsclient", &[]);
        if std::env::var_os("ST_TEST_MINGW").is_some() {
            work.run(
                "rustc",
                &[
                    "--edition=2021",
                    "--crate-type=lib",
                    "--emit=obj",
                    "--target=x86_64-pc-windows-gnu",
                    "-Cpanic=abort",
                    "-O",
                    "host.rs",
                    "-o",
                    "win.o",
                ],
            );
            work.run(
                "x86_64-w64-mingw32-gcc",
                &[
                    "-std=c11",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-O2",
                    "-shared",
                    "api.c",
                    "host.c",
                    "win.o",
                    "-Wl,--out-implib,libst.dll.a",
                    "-o",
                    "st.dll",
                ],
            );
            work.run(
                "x86_64-w64-mingw32-gcc",
                &["-std=c11", "caller.c", "-L.", "-lst", "-o", "winclient.exe"],
            );
            let symbols = work.run("x86_64-w64-mingw32-objdump", &["-p", "st.dll"]);
            assert!(symbols.contains("st_run"));
        }
    }
}
