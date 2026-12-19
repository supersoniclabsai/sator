//! Check the point update between two sets of sweeps across worker boundaries.
mod support;

use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use support::{Scratch, SATOR};

const MIXED: &str = include_str!("../benchmarks/checked/mixed.sator");
const N: u32 = 524_287;
const A: u64 = 0xff01_0203_0aff_05f0;
const B: u32 = 0xface_00ff;

#[test]
fn no_opt_keeps_the_same_source_and_separates_the_sweeps() {
    let dir = Scratch::new("mixed-plans");
    dir.file("mixed.sator", MIXED);
    let script = |args: &[&str]| String::from_utf8(dir.run(SATOR, args, true)).unwrap();
    let fused = script(&["lean", "mixed.sator"]);
    let plain = script(&["lean", "mixed.sator", "--no-opt"]);
    let (source, fused) = fused.split_once("def stPlan ").unwrap();
    let (other, plain) = plain.split_once("def stPlan ").unwrap();
    assert_eq!(source, other);
    for (plan, count) in [(fused, 1), (plain, 3)] {
        let (left, right) = plan.split_once(".point p3 ").unwrap();
        assert_eq!(left.matches(".group ").count(), count);
        assert_eq!(right.matches(".group ").count(), count);
    }
}

fn wide(i: u32) -> u64 {
    u64::MAX - u64::from(i) * 0x123_4500_0001
}

fn request_and_answer() -> (Vec<u8>, Vec<u8>) {
    let src = N - 1;
    let dst = 0u32;
    let mut request = N.to_le_bytes().to_vec();
    let mut answer = Vec::with_capacity(N as usize * 12);
    for i in 0..N {
        let narrow = i.rotate_left(13) ^ 0xaffa_0010;
        request.extend(wide(i).to_le_bytes());
        request.extend(narrow.to_le_bytes());

        // Evaluate the final values in wider integers, reducing only at the
        // output width. The point update copies only the wide field to row 0.
        let a = u128::from(A);
        let b = u64::from(B);
        let old = u128::from(wide(if i == dst { src } else { i }));
        let x = ((old * 65537 + a) ^ a) + 101 + if i == dst { a } else { 0 };
        let y = ((u64::from(narrow) + b) * 65537) ^ b;
        let result = ((x * 33) ^ 15485863) + (1 << 64) - a;
        let tag = (y + (1 << 32) - 1) * 33 + b;
        answer.extend((result as u64).to_le_bytes());
        answer.extend((tag as u32).to_le_bytes());
    }
    request.extend(src.to_le_bytes());
    request.extend(dst.to_le_bytes());
    request.extend(A.to_le_bytes());
    request.extend(B.to_le_bytes());
    (request, answer)
}

fn invoke(exe: &Path, input: &Path, threads: &str, stats: Option<&str>) -> Output {
    let mut cmd = Command::new(exe);
    cmd.arg("--raw")
        .env("ROTAS_THREADS", threads)
        .env_remove("ROTAS_CHECKED_STATS")
        .stdin(fs::File::open(input).unwrap());
    if let Some(value) = stats {
        cmd.env("ROTAS_CHECKED_STATS", value);
    }
    cmd.output().unwrap()
}

fn check(result: Output, expected: &[u8], trace: &str) {
    let stderr = String::from_utf8(result.stderr).unwrap();
    assert!(result.status.success(), "{stderr}");
    assert_eq!(stderr, trace);
    assert_eq!(result.stdout.len(), expected.len());
    if let Some(i) = result.stdout.iter().zip(expected).position(|(a, b)| a != b) {
        panic!("row {}, byte {} differs", i / 12, i % 12);
    }
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn uneven_parallel_and_serial_sweeps_match_every_byte() {
    let dir = Scratch::new("mixed-binary");
    dir.file("mixed.sator", MIXED);
    let (request, answer) = request_and_answer();
    let input = dir.0.join("input.bin");
    fs::write(&input, request).unwrap();

    for separate in [false, true] {
        let name = format!("mixed-{separate}{}", std::env::consts::EXE_SUFFIX);
        let mut args = vec!["build", "mixed.sator"];
        if separate {
            args.push("--no-opt");
        }
        args.extend(["-o", &name]);
        dir.run(SATOR, &args, true);
        let exe = dir.0.join(name);
        for limit in ["1", "4"] {
            // At this length each single sweep earns two slots. Fusing
            // adjacent sweeps raises the budget to the four-worker cap.
            let trace = if separate {
                let workers = if limit == "1" { 1 } else { 2 };
                [7, 6, 6, 6, 6, 6]
                    .map(|cost| {
                        format!("checked rows={N} sweeps=1 cost={cost} workers={workers}\n")
                    })
                    .concat()
            } else {
                [19, 18]
                    .map(|cost| format!("checked rows={N} sweeps=3 cost={cost} workers={limit}\n"))
                    .concat()
            };
            check(invoke(&exe, &input, limit, Some("1")), &answer, &trace);
        }
        for quiet in [None, Some("0")] {
            check(invoke(&exe, &input, "4", quiet), &answer, "");
        }
        for invalid in ["", "0", "257", "-1", "many"] {
            let result = invoke(&exe, &input, invalid, Some("1"));
            assert!(!result.status.success(), "accepted {invalid:?}");
            assert!(result.stdout.is_empty());
            assert_eq!(
                result.stderr,
                b"ROTAS_THREADS must be an integer from 1 to 256\n"
            );
        }
    }
}
