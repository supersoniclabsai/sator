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
fn complete_and_clipped_tiles_use_one_ordered_sum_per_cell() {
    const M: usize = 5;
    const K: usize = 9;
    const N: usize = 65;
    let source = "def main(x:Tensor(F32,5,9),w:Tensor(F32,9,65)):Tensor(F32,5,65)
      matmul(x,w)
    end";
    let module = parse_one(source);
    let f = module.function("main").unwrap();
    let dir = Scratch::new("tensor-ordered-terms");
    let app = build(&dir, source, f);
    let mut x = vec![1f32; M * K];
    for row in x.as_chunks_mut::<K>().0 {
        row[1] += f32::EPSILON;
        row[5] += f32::EPSILON;
    }
    let mut w = vec![0f32; K * N];
    let mut expected = Vec::new();
    for j in 0..N {
        let mut put = |k: usize, value| w[k * N + j] = value;
        let bits = match j % 8 {
            // A contracted second multiply-add would give -2^-46.
            0 => {
                put(0, -1.);
                put(1, 1. - f32::EPSILON);
                0
            }
            // Starting a new partial sum for the second group would give 1.
            1 => {
                put(0, 1.);
                put(4, 16_777_216.);
                put(6, -16_777_216.);
                0
            }
            2 => {
                put(4, -1.);
                put(5, 1. - f32::EPSILON);
                put(8, f32::from_bits(1));
                1
            }
            3 => {
                put(7, f32::INFINITY);
                put(8, f32::NEG_INFINITY);
                CANONICAL_NAN_BITS
            }
            4 => {
                put(8, f32::from_bits(0xff81_1234));
                CANONICAL_NAN_BITS
            }
            5 => {
                put(8, f32::NEG_INFINITY);
                f32::NEG_INFINITY.to_bits()
            }
            6 => {
                put(8, -0.);
                0
            }
            _ => {
                put(8, -3.);
                (-3f32).to_bits()
            }
        };
        expected.push(bits);
    }
    let expected = expected.repeat(M);
    let result = f.run(&[&x, &w]).unwrap();
    assert_eq!(
        result.iter().map(|v| v.to_bits()).collect::<Vec<_>>(),
        expected
    );
    let raw_input: Vec<_> = x.into_iter().chain(w).flat_map(f32::to_le_bytes).collect();
    let bytes: Vec<_> = expected.into_iter().flat_map(u32::to_le_bytes).collect();
    success(raw(&app, &raw_input, "1"), &bytes);
}

#[test]
fn every_depth_remainder_and_bias_stride_overwrites_stale_cells() {
    for (m, k, n) in [
        (1, 1, 1),
        (3, 2, 63),
        (4, 3, 64),
        (5, 4, 65),
        (8, 5, 127),
        (9, 6, 128),
        (11, 7, 129),
        (4, 8, 1),
        (4, 11, 64),
    ] {
        let numbers = |count: usize, step: usize| {
            (0..count)
                .map(|i| ((i * step % 73) as f32 - 36.) / 11.)
                .collect::<Vec<_>>()
        };
        let (x, w) = (numbers(m * k, 17), numbers(k * n, 23));
        for (br, bc) in [(1, 1), (m, 1), (1, n), (m, n)] {
            let bias = numbers(br * bc, 5);
            let source = format!("def main(x:Tensor(F32,{m},{k}),w:Tensor(F32,{k},{n}),b:Tensor(F32,{br},{bc})):Tensor(F32,{m},{n})
              relu(add(matmul(x,w),b))
            end");
            let module = parse_one(&source);
            let f = module.function("main").unwrap();
            let mut output = vec![f32::NAN; m * n];
            let mut scratch = vec![f32::NAN; f.workspace_len()];
            f.run_into(&[&x, &w, &bias], &mut output, &mut scratch)
                .unwrap();
            for i in 0..m {
                for j in 0..n {
                    let mut sum = 0f32;
                    for t in 0..k {
                        sum += x[i * k + t] * w[t * n + j];
                    }
                    let expected = (sum + bias[(i % br) * bc + j % bc]).max(0.);
                    assert_eq!(
                        output[i * n + j].to_bits(),
                        expected.to_bits(),
                        "{source} at {i},{j}"
                    );
                }
            }
        }
    }
}

#[test]
fn wide_parallel_tiles_and_a_shared_operand_match_scalar_binary64() {
    const M: usize = 131;
    const K: usize = 193;
    const N: usize = 173;
    let source = format!("def main(x:Tensor(F64,{M},{K}),w:Tensor(F64,{K},{N}),b:Tensor(F64,1,{N})):Tensor(F64,{M},{N})
      relu(add(matmul(x,w),b))
    end");
    let module = parse_one(&source);
    let f = module.function("main").unwrap();
    let dir = Scratch::new("tensor-binary64-tiles");
    let app = build(&dir, &source, f);
    let numbers = |count: usize, stride: usize| {
        (0..count)
            .map(|i| ((i * stride % 101) as f64 - 50.) / 13.)
            .collect::<Vec<_>>()
    };
    let (x, w, bias) = (numbers(M * K, 11), numbers(K * N, 19), numbers(N, 37));
    let mut expected = Vec::new();
    for row in x.as_chunks::<K>().0 {
        for j in 0..N {
            let mut sum = 0f64;
            for k in 0..K {
                sum += row[k] * w[k * N + j];
            }
            expected.extend((sum + bias[j]).max(0.).to_le_bytes());
        }
    }
    let mut out = vec![f64::NAN; M * N];
    f.run_into64(&[&x, &w, &bias], &mut out, &mut []).unwrap();
    assert_eq!(
        out.into_iter()
            .flat_map(f64::to_le_bytes)
            .collect::<Vec<_>>(),
        expected
    );
    let input: Vec<_> = x
        .into_iter()
        .chain(w)
        .chain(bias)
        .flat_map(f64::to_le_bytes)
        .collect();
    for threads in ["1", "4"] {
        success(raw(&app, &input, threads), &expected);
    }

    let module = parse_one(
        "def square(x:Tensor(F64,65,65)):Tensor(F64,65,65)
        p = matmul(x,x)
        sub(p,x)
    end",
    );
    let square = module.function("square").unwrap();
    let mut data = numbers(65 * 65, 3);
    let mut scratch = vec![f64::NAN; square.workspace_len()];
    let mut out = vec![f64::NAN; data.len()];
    for _ in 0..2 {
        square.run_into64(&[&data], &mut out, &mut scratch).unwrap();
        for (i, row) in data.as_chunks::<65>().0.iter().enumerate() {
            for j in 0..65 {
                let dot = (0..65).fold(0., |s, k| s + row[k] * data[k * 65 + j]);
                assert_eq!(out[i * 65 + j].to_bits(), (dot - row[j]).to_bits());
            }
        }
        data.reverse();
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
