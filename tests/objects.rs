//! ABI tests use separate compilers and execute the linked programs.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod support;
use std::fs;
use support::{Scratch, SATOR};

#[test]
fn spills_around_a_delayed_comparison_preserve_shared_values() {
    let tmp = Scratch::new("spills");
    tmp.file("live.sator", include_str!("support/registers.sator"));
    tmp.file(
        "caller.c",
        r#"#include <assert.h>
#include <stdint.h>
typedef uint32_t W;
extern W st_spill(W);
extern W st_pressure(W,W,W,W,W,W,W);
int main(void) {
    W x = 0;
    for (unsigned i = 0; i < 65536; ++i) {
        W a=x*3, b=x*5, c=x*7, d=x*11, e=x*13, f=x*17, g=x*19, h=x*23;
        W pick = g < h ? f : e;
        W want = ((a+b) ^ (c+d)) + ((e^f) + (g^h)) + (pick^a);
        assert(st_spill(x) == want);
        assert(st_pressure(a,b,c,d,e,f,g) == a+b+c+d+e+f+g);
        x = x * 1664525u + 1013904223u;
    }
}
"#,
    );
    for entry in ["pressure", "spill"] {
        tmp.run(
            SATOR,
            &[
                "obj",
                "live.sator",
                "--entry",
                entry,
                "-o",
                &format!("{entry}.o"),
            ],
            true,
        );
    }
    tmp.run(
        "cc",
        &["-O2", "caller.c", "spill.o", "pressure.o", "-o", "live"],
        true,
    );
    tmp.run("./live", &[], true);
}

#[test]
fn six_live_values_from_nine_abi_locations() {
    let tmp = Scratch::new("abi-positions");
    tmp.file("positions.sator", include_str!("support/registers.sator"));
    tmp.file(
        "caller.c",
        r#"#include <assert.h>
#include <stdint.h>
typedef uint32_t W;
extern W st_positions(W,W,W,W,W,W,W,W,W);
int main(void) {
    const W booleans[] = {0, 1, 256, 0x80000000u, UINT32_MAX};
    for (int i=0; i<5; ++i) for (int j=0; j<5; ++j) for (int k=0; k<5; ++k) {
        W a=booleans[i], e=booleans[j], h=booleans[k];
        W got=st_positions(a,UINT32_MAX,11,12,e,13,37,h,3);
        assert(got == (((!!a) ^ (!!e) ^ (!!h)) ? 2u : 37u));
    }
}
"#,
    );
    for (file, mode) in [("registers.o", true), ("stack.o", false)] {
        let mut args = vec!["obj", "positions.sator", "--entry", "positions", "-o", file];
        if !mode {
            args.push("--no-opt");
        }
        tmp.run(SATOR, &args, true);
        tmp.run("cc", &["-O2", "caller.c", file, "-o", "positions"], true);
        tmp.run("./positions", &[], true);
    }
}

#[test]
fn c_and_rust_call_leaf_objects() {
    let tmp = Scratch::new("leaf");
    tmp.file(
        "math.sator",
        r#"def mix(a:U32,b:U32,c:U32,d:U32,e:U32,f:U32,g:U32,h:U32,q:Bool):U32
  if q
    a * b + c * d + e * f + g * h
  else
    h
  end
end
def identity(x:Bool):Bool
 x
end
"#,
    );
    tmp.file(
        "use.c",
        r#"#include <assert.h>
unsigned st_mix(unsigned,unsigned,unsigned,unsigned,unsigned,unsigned,unsigned,unsigned,unsigned);
unsigned st_identity(unsigned);
int main(void) {
  assert(st_identity(0u)==0u && st_identity(128u)==1u);
  assert(st_mix(1,2,3,4,5,6,7,8,0)==8u);
  assert(st_mix(1,2,3,4,5,6,7,8,0x80000000u)==100u);
  assert(st_mix(0xffffffffu,3,0,0,0,0,0,0,1)==0xfffffffdu);
}
"#,
    );
    tmp.file(
        "use.rs",
        r#"extern "C" {
    fn st_mix(a:u32,b:u32,c:u32,d:u32,e:u32,f:u32,g:u32,h:u32,q:u32) -> u32;
}
fn main() {
    for i in 0u32..10000 {
        let got = unsafe { st_mix(i,2,3,4,5,6,7,i,i % 3) };
        assert_eq!(got, if i % 3 == 0 { i } else { i * 9 + 42 });
    }
}
"#,
    );
    tmp.run(
        SATOR,
        &["obj", "math.sator", "--entry", "identity", "-o", "truth.o"],
        true,
    );
    for file in ["regs.o", "frame.o"] {
        let mut args = vec!["obj", "math.sator", "--entry", "mix", "-o", file];
        if file == "frame.o" {
            args.push("--no-opt");
        }
        tmp.run(SATOR, &args, true);
        tmp.run(SATOR, &args, false);
        tmp.run(
            "cc",
            &["-O3", "use.c", "truth.o", file, "-o", "test-c"],
            true,
        );
        tmp.run("./test-c", &[], true);
        tmp.run(
            "rustc",
            &[
                "-O",
                "use.rs",
                &format!("-Clink-arg={file}"),
                "-o",
                "test-rust",
            ],
            true,
        );
        tmp.run("./test-rust", &[], true);
    }
}

#[test]
fn sator_object_imports_require_the_same_lowered_signature() {
    let tmp = Scratch::new("typed");
    tmp.file("sum.sator", include_str!("../examples/soma.sator"));
    tmp.run(
        SATOR,
        &[
            "obj",
            "sum.sator",
            "--entry",
            "soma_saturada",
            "-o",
            "sum.o",
        ],
        true,
    );
    let source = "extern sator soma_saturada(a:U32,b:U32):U32\ndef main(x:U32):U32\n soma_saturada(x,2)\nend\n";
    tmp.file("main.sator", source);
    tmp.run(
        SATOR,
        &["build", "main.sator", "--link", "sum.o", "-o", "app"],
        true,
    );
    assert_eq!(tmp.run("./app", &["40"], true), b"42\n");
    assert_eq!(tmp.run("./app", &["4294967294"], true), b"4294967295\n");
    // This disagreement can be caught by the native linker even when the
    // machine-level calling convention uses a 32-bit register for both types.
    tmp.file(
        "bad.sator",
        &source.replace("b:U32", "b:Bool").replace("x,2", "x,true"),
    );
    tmp.run(SATOR, &["check", "bad.sator"], true);
    tmp.run(
        SATOR,
        &["build", "bad.sator", "--link", "sum.o", "-o", "mismatch"],
        false,
    );
    assert!(!tmp.0.join("mismatch").exists());
}

#[test]
fn foreign_objects_are_linked_into_one_program() {
    let tmp = Scratch::new("host");
    tmp.file("host.sator", "extern c delta(x : U32) : U32\nextern rust times2(x : U32) : U32\ndef main(x : U32, ok : Bool) : U32\nif ok\ntimes2(delta(x))\nelse\nx\nend\nend\n");
    tmp.file("delta.c", "unsigned delta(unsigned x) { return x+2; }");
    tmp.file(
        "twice.rs",
        r#"#[no_mangle] pub extern "C" fn times2(x:u32)->u32 { x.wrapping_mul(2) }"#,
    );
    tmp.run("cc", &["-c", "delta.c", "-o", "c.o"], true);
    tmp.run(
        "rustc",
        &[
            "-O",
            "--crate-type=lib",
            "--emit=obj",
            "twice.rs",
            "-o",
            "rs.o",
        ],
        true,
    );
    tmp.run(SATOR, &["obj", "host.sator", "-o", "host.o"], true);
    tmp.run(
        SATOR,
        &["build", "host.sator", "--link", "c.o", "-o", "missing"],
        false,
    );
    assert!(!tmp.0.join("missing").exists());
    tmp.run(
        SATOR,
        &[
            "build",
            "host.sator",
            "--link",
            "c.o",
            "--link",
            "rs.o",
            "-o",
            "app",
        ],
        true,
    );
    for name in ["c.o", "rs.o", "host.o", "host.sator", "delta.c", "twice.rs"] {
        fs::remove_file(tmp.0.join(name)).unwrap();
    }
    assert_eq!(tmp.run("./app", &["19", "1"], true), b"42\n");
    assert_eq!(
        tmp.run("./app", &["4294967295", "0"], true),
        b"4294967295\n"
    );
    for bad in [
        &["1", "2"][..],
        &["-1", "0"],
        &["4294967296", "0"],
        &["", "0"],
        &["1"],
        &["1", "0", "0"],
    ] {
        assert!(tmp.run("./app", bad, false).is_empty());
    }
}
