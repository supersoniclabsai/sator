//! Repeated reduction of pure scalar plans and independent row batches.
//! Build and run as described in research/ownership.md.
#![forbid(unsafe_code)]

use sator::ir::{Function, Inst, Op, Ty};
use sator::mir::Net;
use std::hint::black_box;
use std::mem::size_of;
use std::time::Instant;

const WIDTH: usize = 2;
const SAMPLES: usize = 11;

fn method(rounds: usize) -> Function {
    let mut body = Vec::new();
    let mut x = 0;
    for _ in 0..rounds {
        let u = WIDTH + body.len();
        body.extend([
            Inst::Binary(Op::Mul, x, x),
            Inst::Binary(Op::Add, u, 1),
            Inst::Binary(Op::Xor, u + 1, x),
            Inst::Binary(Op::Lt, u, x),
            Inst::Select(u + 3, u + 2, u + 1),
        ]);
        x = u + 4;
    }
    Function {
        name: "measure".into(),
        params: vec![("x".into(), Ty::U32), ("y".into(), Ty::U32)],
        ret: Ty::U32,
        body,
        result: x,
    }
}

fn reference(row: &[u32], rounds: usize) -> u32 {
    let mut x = row[0];
    for _ in 0..rounds {
        let u = x.wrapping_mul(x);
        let v = u.wrapping_add(row[1]);
        x = if u < x { v ^ x } else { v };
    }
    x
}

fn report(label: &str, mut samples: Vec<f64>) {
    samples.sort_unstable_by(f64::total_cmp);
    let median = samples[SAMPLES / 2];
    let mut deviations: Vec<_> = samples.iter().map(|&x| (x - median).abs()).collect();
    deviations.sort_unstable_by(f64::total_cmp);
    println!(
        "{label} median {median:.2} ns MAD {:.2} ns range {:.2}..{:.2} ns",
        deviations[SAMPLES / 2],
        samples[0],
        samples[SAMPLES - 1]
    );
}

fn measure(rounds: usize, rows: usize) {
    let f = method(rounds);
    let net = Net::compile(&f).unwrap();
    let (_, stats) = net.reduce_with_stats(&[0, 0]).unwrap();
    let plan = net.prepare().unwrap();
    let mut worker = plan.worker().unwrap();
    println!(
        "{rounds} rounds, {rows} rows, wires {}, wire bytes {}, peak live {}, schedule bytes {}, frame bytes {}",
        stats.wires,
        stats.wires * size_of::<Option<u32>>(),
        stats.peak_live,
        plan.code_bytes(),
        plan.words() * size_of::<u32>()
    );
    let labels = [
        "prepare",
        "direct",
        "worker",
        "batch1",
        "batch4-packed",
        "batch4-spaced",
    ];
    let mut timings = labels.map(|_| Vec::with_capacity(SAMPLES));
    let mut seed = 31u32;
    for s in 0..=SAMPLES {
        let inputs: Vec<u32> = (0..rows * WIDTH)
            .map(|_| {
                seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                seed
            })
            .collect();
        let expected: Vec<_> = inputs
            .chunks_exact(WIDTH)
            .map(|row| reference(row, rounds))
            .collect();
        for i in 0..labels.len() {
            let k = (s + i) % labels.len();
            let input = black_box(inputs.as_slice());
            let start = Instant::now();
            let ns = if k == 0 {
                for _ in 0..256 {
                    black_box(net.prepare().unwrap());
                }
                start.elapsed().as_secs_f64() * 1e9 / 256.0
            } else {
                let output: Vec<_> = match k {
                    1 => input
                        .chunks_exact(WIDTH)
                        .map(|r| net.reduce(r).unwrap())
                        .collect(),
                    2 => input
                        .chunks_exact(WIDTH)
                        .map(|r| worker.reduce(r).unwrap())
                        .collect(),
                    _ => plan
                        .reduce_batch(
                            input,
                            rows,
                            if k == 3 { 1 } else { 4 },
                            (rows + plan.words() * 4 + if k == 5 { 45 } else { 0 }) * 4,
                        )
                        .unwrap(),
                };
                let elapsed = start.elapsed();
                assert_eq!(output, expected);
                elapsed.as_secs_f64() * 1e9 / rows as f64
            };
            if s > 0 {
                timings[k].push(ns);
            }
        }
    }
    for (label, samples) in labels.into_iter().zip(timings) {
        report(label, samples);
    }
}

fn main() {
    println!(
        "available CPUs {}",
        std::thread::available_parallelism().unwrap()
    );
    measure(1, 262144);
    measure(32, 32768);
    measure(32, 64);
}
