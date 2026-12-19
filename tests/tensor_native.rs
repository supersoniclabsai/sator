//! Compile the public standalone output and compare it with typed CPU
//! execution and independent word-level oracles.
mod support;

use sator::tensor::{parse, Function, Module, CANONICAL_NAN64_BITS, CANONICAL_NAN_BITS};
use std::io::Write;
use std::process::{Command, Output, Stdio};
use support::{Scratch, SATOR};

fn parse_one(source: &str) -> Module {
    parse(&[("method.sator", source)]).unwrap()
}

fn build(dir: &Scratch, source: &str, function: &Function) -> std::path::PathBuf {
    dir.file("method.sator", source);
    let code = function.emit_rust().unwrap();
    assert!(code.starts_with("#![forbid(unsafe_code)]"));
    assert!(!code.contains("include_str!") && !code.contains("extern crate"));
    let rust = dir.run(SATOR, &["rust", "method.sator"], true);
    assert_eq!(
        std::str::from_utf8(&rust).unwrap().trim_end(),
        code.trim_end()
    );
    let name = format!("program{}", std::env::consts::EXE_SUFFIX);
    dir.run(SATOR, &["build", "method.sator", "-o", &name], true);
    dir.0.join(name)
}

fn raw(exe: &std::path::Path, data: &[u8], threads: &str) -> Output {
    let mut child = Command::new(exe)
        .env("ROTAS_THREADS", threads)
        .arg("--raw")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(data).unwrap();
    child.wait_with_output().unwrap()
}

fn success(got: Output, expected: &[u8]) {
    assert!(
        got.status.success(),
        "{}",
        String::from_utf8_lossy(&got.stderr)
    );
    assert!(got.stderr.is_empty());
    assert_eq!(got.stdout.len(), expected.len());
    if let Some(offset) = got.stdout.iter().zip(expected).position(|(x, y)| x != y) {
        panic!(
            "mismatch at byte {offset}, got {} expected {}",
            got.stdout[offset], expected[offset]
        );
    }
}

fn rejected(got: Output, expected: &str) {
    assert!(!got.status.success() && got.stdout.is_empty());
    assert_eq!(got.stderr, format!("{expected}\n").as_bytes());
}

#[test]
fn text_matches_the_cli_and_raw_identity_observes_every_word() {
    for kind in ["F32", "F64"] {
        let dir = Scratch::new(&format!("tensor-native-identity-{kind}"));
        let source = format!(
            "def _id__u(unused:Tensor({kind},1,1),x:Tensor({kind},2,4)):Tensor({kind},2,4)\nx\nend"
        );
        let module = parse_one(&source);
        let app = build(&dir, &source, &module.functions()[0]);
        let values = ["0", " 0,-0, +inf,-INFINITY,NaN, .25, -10e-1, +2.0 "];
        let csv = dir.run(
            SATOR,
            &["tensor", "method.sator", "--", values[0], values[1]],
            true,
        );
        assert_eq!(csv, b"0,-0,inf,-inf\nNaN,0.25,-1,2\n");
        std::fs::remove_file(dir.0.join("method.sator")).unwrap();
        let text = |args: &[&str]| {
            Command::new(&app)
                .env_remove("ROTAS_THREADS")
                .args(args)
                .output()
                .unwrap()
        };
        success(text(&values), &csv);
        for args in [&["1"][..], &["1", "2", "3"][..]] {
            rejected(text(args), "_id__u expects 2 matrices");
        }
        rejected(text(&["--raw", "0"]), "--raw expects no matrix arguments");
        for field in ["", " ", "0,", "0,,1", "NaN(1)", "1e", "0x10", "--anything"] {
            rejected(text(&["1", field]), &format!("invalid {kind} in x"));
        }
        for (fields, n) in [("1,2", 2), ("1,2,3,4,5,6,7,8,9", 9)] {
            rejected(
                text(&["1", fields]),
                &format!("x needs Tensor({kind}, 2, 4), got {n} elements"),
            );
        }
        for invalid in ["0", "257", "-1", "one"] {
            rejected(
                raw(&app, &[], invalid),
                "ROTAS_THREADS must be an integer from 1 to 256",
            );
        }

        let (mut data, expected): (Vec<u8>, Vec<u8>) = if kind == "F32" {
            let mut bits = [
                0, 0x80000000, 1, 0x80000001, 0x7f800000, 0xff800000, 0xff800001, 0x7fc12345,
            ];
            let data = bits.into_iter().flat_map(u32::to_le_bytes).collect();
            bits[6..].fill(CANONICAL_NAN_BITS);
            (data, bits.into_iter().flat_map(u32::to_le_bytes).collect())
        } else {
            let mut bits = [
                0,
                0x8000000000000000,
                1,
                0x8000000000000001,
                0x7ff0000000000000,
                0xfff0000000000000,
                0xfff0000000000001,
                0x7ff8123456789abc,
            ];
            let data = bits.into_iter().flat_map(u64::to_le_bytes).collect();
            bits[6..].fill(CANONICAL_NAN64_BITS);
            (data, bits.into_iter().flat_map(u64::to_le_bytes).collect())
        };
        let bytes = if kind == "F32" { 4 } else { 8 };
        data.splice(0..0, vec![0x3d; bytes]);
        success(raw(&app, &data, "1"), &expected);
        success(raw(&app, &data, "256"), &expected);
        for n in [0, bytes - 1, bytes, data.len() - bytes, data.len() - 1] {
            rejected(raw(&app, &data[..n], "1"), "truncated tensor input");
        }
        data.push(0);
        rejected(raw(&app, &data, "1"), "trailing tensor input");

        #[cfg(target_os = "linux")]
        {
            use std::fs::File;
            let bad = Command::new(&app)
                .env_remove("ROTAS_THREADS")
                .stdin(File::open(&dir.0).unwrap())
                .arg("--raw")
                .output()
                .unwrap();
            rejected(bad, "tensor input failed");
            let full = File::options().write(true).open("/dev/full").unwrap();
            let bad = Command::new(&app)
                .env_remove("ROTAS_THREADS")
                .stdout(full)
                .args(values)
                .output()
                .unwrap();
            rejected(bad, "tensor output failed");
        }
    }
}

#[test]
fn clipped_parallel_product_uses_ordered_terms_then_bias() {
    const M: usize = 131;
    const K: usize = 193;
    const N: usize = 173;
    let dir = Scratch::new("tensor-native-product");
    let source = format!("def layer(x:Tensor(F32,{M},{K}),w:Tensor(F32,{K},{N}),b:Tensor(F32,{N},1)):Tensor(F32,{M},{N})
  p = matmul(x,w)
  bias = transpose(b)
  relu(add(p,bias))
end");
    let module = parse_one(&source);
    let f = module.function("layer").unwrap();
    assert_eq!(f.kernel_count(), 2);
    let app = build(&dir, &source, f);
    let numbers = |n, step| {
        (0..n)
            .map(|i: usize| ((i * step % 113) as f32 - 56.) / 7.)
            .collect::<Vec<_>>()
    };
    let (x, w, b) = (numbers(M * K, 5usize), numbers(K * N, 31), numbers(N, 11));
    let inputs = [x.as_slice(), w.as_slice(), b.as_slice()];
    let data: Vec<_> = inputs
        .iter()
        .flat_map(|xs| xs.iter().flat_map(|v| v.to_le_bytes()))
        .collect();
    let mut expected = Vec::new();
    for row in x.as_chunks::<K>().0 {
        for col in 0..N {
            let mut sum = 0.0f32;
            for k in 0..K {
                sum += row[k] * w[k * N + col];
            }
            expected.extend((sum + b[col]).max(0.).to_le_bytes());
        }
    }
    let same: Vec<_> = f
        .run(&inputs)
        .unwrap()
        .into_iter()
        .flat_map(f32::to_le_bytes)
        .collect();
    assert_eq!(same, expected);
    for workers in ["1", "2", "4", "16"] {
        success(raw(&app, &data, workers), &expected);
    }
}

#[test]
fn binary64_sharing_broadcasts_sums_and_separate_rounding() {
    let source =
        "def score(x:Tensor(F64,2,2), w:Tensor(F64,2,3), scale:Tensor(F64,1,1)):Tensor(F64,2,3)
      p = matmul(x,w)
      activated = relu(p)
      columns = sum_rows(mul(activated,scale))
      rows = sum_cols(sub(p,activated))
      add(rows,columns)
    end";
    let dir = Scratch::new("tensor-native-f64");
    let module = parse_one(source);
    let f = module.function("score").unwrap();
    let app = build(&dir, source, f);
    let epsilon = 2f64.powi(-27);
    let x = [1., 1. + epsilon, 2., 1.];
    let w = [-1., 1., 2., 1. - epsilon, 0., 1.];
    let scale = [1. + f64::EPSILON];
    let inputs = [x.as_slice(), w.as_slice(), scale.as_slice()];
    let data: Vec<_> = inputs
        .iter()
        .flat_map(|xs| xs.iter().flat_map(|v| v.to_le_bytes()))
        .collect();
    let mut rows = [0f64; 2];
    let mut cols = [0f64; 3];
    for i in 0..2 {
        for j in 0..3 {
            let dot = x[i * 2] * w[j] + x[i * 2 + 1] * w[3 + j];
            let positive = dot.max(0.);
            rows[i] += dot - positive;
            cols[j] += positive * scale[0];
        }
    }
    let mut expected = Vec::new();
    for row in rows {
        for col in cols {
            expected.extend((row + col).to_le_bytes());
        }
    }
    // A fused second product at (0,0) would leave a negative residual
    // of 2^-54 in the row sum instead of the separately rounded zero.
    assert_eq!(&expected[..8], &0f64.to_le_bytes());
    let same: Vec<_> = f
        .run64(&inputs)
        .unwrap()
        .into_iter()
        .flat_map(f64::to_le_bytes)
        .collect();
    assert_eq!(same, expected);
    success(raw(&app, &data, "4"), &expected);
}

#[test]
fn native_source_has_bounded_metadata_and_no_guest_symbols() {
    let label = "unused_label_".repeat(1024);
    let text =
        format!("def _test({label}:Tensor(F32,1,1)):Tensor(F32,1,1)\n add({label},{label})\nend");
    let module = parse_one(&text);
    let code = module.functions()[0].emit_rust().unwrap();
    assert_eq!(code.matches(&label).count(), 1);
    assert!(!code.contains("fn _test"));
    let names = (0..4097)
        .map(|i| format!("x{i}:Tensor(F32,1,1)"))
        .collect::<Vec<_>>()
        .join(",");
    let source = format!("def id({names}):Tensor(F32,1,1)\nx0\nend");
    let module = parse_one(&source);
    assert!(module.functions()[0]
        .emit_rust()
        .unwrap_err()
        .contains("4096"));
}
