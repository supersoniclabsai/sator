//! Byte-level checks of the standalone and CLI interfaces of checked procedures.
mod support;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use support::{Scratch, SATOR};

fn build(dir: &Scratch, src: &str) -> PathBuf {
    dir.file("main.sator", src);
    let name = format!("checked{}", std::env::consts::EXE_SUFFIX);
    dir.run(SATOR, &["build", "main.sator", "-o", &name], true);
    dir.0.join(name)
}

// A file also lets the child reject an oversized request after its header
// without leaving the test harness blocked on a pipe.
fn invoke(dir: &Scratch, exe: &Path, args: &[&str], input: &[u8]) -> Output {
    let path = dir.0.join("request.bin");
    fs::write(&path, input).unwrap();
    Command::new(exe)
        .args(args)
        .current_dir(&dir.0)
        .env_remove("ROTAS_THREADS")
        .env_remove("ROTAS_CHECKED_STATS")
        .stdin(fs::File::open(path).unwrap())
        .output()
        .unwrap()
}

fn success(result: Output, expected: &[u8]) {
    assert!(
        result.status.success() && result.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout.len(), expected.len());
    if let Some(offset) = result.stdout.iter().zip(expected).position(|(a, b)| a != b) {
        panic!(
            "byte {offset} was {}, expected {}",
            result.stdout[offset], expected[offset]
        );
    }
}

fn rejected(result: Output, reason: &str) {
    assert!(!result.status.success());
    assert!(result.stdout.is_empty());
    assert_eq!(result.stderr, format!("{reason}\n").as_bytes());
}

fn record(buf: &mut Vec<u8>, value: u64, tag: u32) {
    buf.extend(value.to_le_bytes());
    buf.extend(tag.to_le_bytes());
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn raw_transfer_checks_indices_and_preserves_every_byte() {
    const AMOUNT: u64 = 0xf0fd_0a12_feff_00ff;
    let dir = Scratch::new("raw-transfer");
    let exe = build(&dir, include_str!("../examples/transfer.sator"));
    let raw = |bytes: &[u8]| invoke(&dir, &exe, &["--raw"], bytes);
    let transfer = |from: u32, to: u32| {
        let mut data = 2_u32.to_le_bytes().to_vec();
        record(&mut data, 0, 0x0a00_ff00);
        record(&mut data, u64::MAX, 0xff00_000a);
        data.extend(from.to_le_bytes());
        data.extend(to.to_le_bytes());
        data.extend(AMOUNT.to_le_bytes());
        data
    };
    let mut expected = Vec::new();
    record(&mut expected, AMOUNT.wrapping_neg(), 0x0a00_ff00);
    record(&mut expected, AMOUNT - 1, 0xff00_000a);
    let mut input = transfer(0, 1);
    success(raw(&input), &expected);
    success(
        invoke(
            &dir,
            Path::new(SATOR),
            &["run", "main.sator", "--", "--raw"],
            &input,
        ),
        &expected,
    );

    rejected(raw(&transfer(0, 0)), "precondition failed");
    rejected(raw(&transfer(0, 2)), "index out of range");
    rejected(raw(&transfer(u32::MAX, 1)), "index out of range");
    rejected(
        invoke(&dir, &exe, &["--raw", "1"], &input),
        "--raw expects no arguments",
    );
    // The last byte of the second tag is also the last byte of stdout.
    *expected.last_mut().unwrap() = b'\n';
    input[4 + expected.len() - 1] = b'\n';
    success(raw(&input), &expected);
    // Cut inside the count, record, position and final U64 respectively.
    for len in [3, 15, 31, input.len() - 1] {
        rejected(raw(&input[..len]), "truncated raw input");
    }
    input.push(0);
    rejected(raw(&input), "trailing raw input");
}

const UPDATE: &str = r#"struct Item
  value : U64
  tag : U32
end
checked def update(n : U32, a : MutVec(Item,n), step : U64, b : Vec(U32,n), delta : U32, c : MutVec(U32,n)) : Unit
  writes a[*].value, c[*]
  ensures forall i in 0...n, a[i].value == old(a[i].value) + step
  ensures forall i in 0...n, c[i] == old(c[i]) + old(b[i]) + delta
  for i in 0...n
    a[i].value = a[i].value + step
    c[i] = c[i] + b[i] + delta
  end
end"#;

fn mixed(n: u32) -> (Vec<u8>, Vec<u8>) {
    let mut data = n.to_le_bytes().to_vec();
    let mut expected = Vec::new();
    for i in 0..n {
        let v = u64::from(i) << 32;
        let tag = 0xff00_0a00 ^ i;
        record(&mut data, v, tag);
        record(&mut expected, v.wrapping_sub(1), tag);
    }
    data.extend(u64::MAX.to_le_bytes());
    for i in 0..n {
        data.extend((2 * i).to_le_bytes());
    }
    data.extend(u32::MAX.to_le_bytes());
    for i in 0..n {
        data.extend((i + 1).to_le_bytes());
        expected.extend((3 * i).to_le_bytes());
    }
    (data, expected)
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn raw_regions_follow_parameter_order_and_respect_the_cell_budget() {
    let dir = Scratch::new("raw-regions");
    let exe = build(&dir, UPDATE);
    let raw = |bytes: &[u8]| invoke(&dir, &exe, &["--raw"], bytes);
    let (empty, _) = mixed(0);
    success(raw(&empty), b"");
    success(
        invoke(
            &dir,
            Path::new(SATOR),
            &["run", "main.sator", "--", "--raw"],
            &empty,
        ),
        b"",
    );
    // The two scalar arguments are required even when both output regions are empty.
    rejected(raw(&empty[..4]), "truncated raw input");
    // A 32 KiB block fits exactly 2730 complete twelve-byte records.
    const LIMIT: u32 = 1_048_576 / 4;
    for n in [1, 2730, 2731, LIMIT] {
        let (data, expected) = mixed(n);
        success(raw(&data), &expected);
    }
    // The read-only region contributes to the allocation limit as well.
    for n in [LIMIT + 1, u32::MAX] {
        rejected(raw(&n.to_le_bytes()), "too many cells");
    }
}
