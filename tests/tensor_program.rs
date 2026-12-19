//! The protocol can also run in CPU-only CI. Real CUDA checks and memcheck
//! live in tools/check_tensor_gpu.py.

#[cfg(target_os = "linux")]
mod support;

use sator::tensor::parse;

fn image() -> [u8; 64] {
    let mut h = [0; 64];
    h[..9].copy_from_slice(b"\x7fELF\x02\x01\x01\x33\x07");
    h[16..20].copy_from_slice(&[2, 0, 190, 0]);
    h[48] = 75;
    h
}

#[test]
fn keeps_the_entire_driver_and_image_checks() {
    let src = "def copy(x:Tensor(F64,1,3)):Tensor(F64,1,3)\nx\nend";
    let m = parse(&[("copy.sator", src)]).unwrap();
    let f = m.function("copy").unwrap();
    let program = f.emit_gpu_program(&image()).unwrap();
    let library = f.emit_driver(&image()).unwrap();
    assert!(program.starts_with(&library));
    assert_eq!(program.matches("st_image[]").count(), 1);
    assert!(program.contains("#define ST_CALL st_tensor_copy"));
    assert!(program.contains("_setmode(_fileno(stdout), _O_BINARY)"));
    assert!(program.contains("_setmode(_fileno(stdin), _O_BINARY)"));
    assert!(!program.contains("cuModuleLoad("));
    for i in [0, 4, 5, 6, 7, 8, 16, 17, 18, 19, 48] {
        let mut bad = image();
        bad[i] = u8::from(bad[i] == 0);
        assert!(f.emit_gpu_program(&bad).is_err());
    }
    let private = src.replace("copy", "_private");
    let m = parse(&[("private.sator", &private)]).unwrap();
    assert!(m
        .function("_private")
        .unwrap()
        .emit_gpu_program(&image())
        .is_err());
}

#[cfg(target_os = "linux")]
mod host {
    use super::{
        image, parse,
        support::{Scratch, SATOR},
    };
    use std::fs::File;
    use std::io::Write;
    use std::process::{Command, Output, Stdio};

    // Exercise the actual program suffix with the checked C ABI in place of
    // the CUDA library. The CPU test environment needs neither headers nor
    // a device. Force a failure at each application allocation and after the
    // first formatted field.
    const FAULTS: &str = r#"
#include <stdio.h>
#include <stdlib.h>
static void *test_alloc(size_t n) {
    static int count;
    const char *at = getenv("ST_TEST_ALLOC");
    if (at && ++count == atoi(at)) return NULL;
    return malloc(n);
}
static int fields;
#define malloc test_alloc
#define st_tensor_probe(...) (getenv("ST_TEST_DRIVER") ? 91 : st_tensor_probe(__VA_ARGS__))
#define snprintf(...) (getenv("ST_TEST_FORMAT") && ++fields == 2 ? -1 : snprintf(__VA_ARGS__))
"#;

    fn build(element: &str, label: &str) -> Scratch {
        let src = format!(
            "def probe(x:Tensor({element},2,3),y:Tensor({element},1,1)):Tensor({element},2,3)\n\
             transpose(transpose(x))\nend"
        );
        let m = parse(&[("probe.sator", &src)]).unwrap();
        let f = m.function("probe").unwrap();
        let library = f.emit_driver(&image()).unwrap();
        let program = f.emit_gpu_program(&image()).unwrap();
        let main = program.strip_prefix(&library).unwrap();
        let cpu = f.emit_c().unwrap();
        let stub = format!(
            "{cpu}\nenum {{ ST_INPUTS = 2, ST_RESULT = 6, ST_WORK = {} }};\n\
             static const size_t st_words[] = {{6,1}};\n{FAULTS}\n{main}",
            f.workspace_len()
        );
        let dir = Scratch::new(&format!("tensor-program-{label}"));
        dir.file("probe.sator", &src);
        dir.file("probe.c", &stub);
        dir.run(
            "cc",
            &[
                "-O2",
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-ffp-contract=off",
                "probe.c",
                "-o",
                "probe",
            ],
            true,
        );
        dir
    }

    fn raw(dir: &Scratch, input: &[u8]) -> Output {
        let mut p = Command::new(dir.0.join("probe"))
            .arg("--raw")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        p.stdin.take().unwrap().write_all(input).unwrap();
        p.wait_with_output().unwrap()
    }

    fn rejected(out: Output, message: &str) {
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains(message));
    }

    #[test]
    fn text_and_binary_protocols_in_both_widths() {
        for (kind, tiny, high, bits) in [
            ("F32", "1.40129846e-45", "3.40282347e38", 32),
            ("F64", "5e-324", "1.7976931348623157e308", 64),
        ] {
            let dir = build(kind, kind);
            let input = format!("\t-0 ,+{tiny}, {high},nAn ,\u{3000}+Inf,-inFINity\u{a0}");
            let out = dir.run("./probe", &[&input, "1"], true);
            let reference = dir.run(SATOR, &["tensor", "probe.sator", "--", &input, "1"], true);
            let values = |bytes: &[u8]| {
                let str = std::str::from_utf8(bytes).unwrap();
                let rows = str
                    .strip_suffix('\n')
                    .unwrap()
                    .split('\n')
                    .collect::<Vec<_>>();
                assert_eq!(rows.len(), 2);
                assert!(rows.iter().all(|r| r.split(',').count() == 3));
                str.trim_end()
                    .split([',', '\n'])
                    .flat_map(|v| {
                        if bits == 32 {
                            v.parse::<f32>().unwrap().to_le_bytes().to_vec()
                        } else {
                            v.parse::<f64>().unwrap().to_le_bytes().to_vec()
                        }
                    })
                    .collect::<Vec<_>>()
            };
            assert_eq!(values(&out), values(&reference));
            assert!(out.starts_with(b"-0,") && out.ends_with(b"NaN,inf,-inf\n"));
            // Just above the half-way point for the first step after 1.0f.
            // Parsing through binary64 would round twice and choose 1.0f.
            let edge =
                "1.000000059604644775390625000000000001,1e9999,-1e9999,1e-9999,-1e-9999,+nan";
            let converted = dir.run("./probe", &[edge, "0"], true);
            let reference = dir.run(SATOR, &["tensor", "probe.sator", "--", edge, "0"], true);
            assert_eq!(values(&converted), values(&reference));
            if bits == 32 {
                assert_eq!(values(&converted)[..4], 0x3f80_0001u32.to_le_bytes());
            }
            let mut bytes = values(&out);
            let width = bits / 8;
            let expected = bytes.clone();
            bytes[3 * width..4 * width].fill(0xff);
            bytes.extend_from_slice(&[0; 8][..width]);
            let good = raw(&dir, &bytes);
            assert!(good.status.success() && good.stderr.is_empty());
            assert_eq!(good.stdout, expected);
            for n in [0, 1, width * 6, bytes.len() - 1] {
                rejected(raw(&dir, &bytes[..n]), "truncated");
            }
            bytes.push(0);
            rejected(raw(&dir, &bytes), "trailing");
        }
    }

    #[test]
    fn malformed_fields_and_failures_never_publish() {
        // Keep this fixture separate from the parallel width tests.
        let dir = build("F32", "faults");
        let row = "1,2,3,4,5,6";
        for args in [vec![], vec![row], vec![row, "1", "2"], vec!["--raw", "1"]] {
            assert!(dir.run("./probe", &args, false).is_empty());
        }
        for bad in [
            "", " ", "1,2", "1,", "1junk", ".", "1e+", "0x1p+2", "NaN(1)", "nan()", "infA", "1_0",
            "1 9", "--raw", "+ 2", "+", "1.0.0",
        ] {
            assert!(dir.run("./probe", &[row, bad], false).is_empty());
        }
        assert_eq!(
            dir.run("./probe", &[".1e1,2.,3,4,5,6", "0"], true),
            b"1,2,3\n4,5,6\n"
        );
        for (var, count, message) in [
            ("ST_TEST_ALLOC", 5, "allocation"),
            ("ST_TEST_DRIVER", 1, "driver failed (91)"),
            ("ST_TEST_FORMAT", 1, "formatting"),
        ] {
            for i in 1..=count {
                let out = Command::new(dir.0.join("probe"))
                    .args([row, "1"])
                    .env(var, i.to_string())
                    .output()
                    .unwrap();
                rejected(out, message);
            }
        }
        let read = Command::new(dir.0.join("probe"))
            .arg("--raw")
            .stdin(File::open(&dir.0).unwrap())
            .output()
            .unwrap();
        rejected(read, "input failed");
        let write = Command::new(dir.0.join("probe"))
            .args([row, "1"])
            .stdout(File::options().write(true).open("/dev/full").unwrap())
            .output()
            .unwrap();
        rejected(write, "output failed");
    }
}
