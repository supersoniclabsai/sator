//! Single-thread cost of one worker's dynamic storage operations.
//! Build directly with rustc as described in research/ownership.md.

#[path = "../src/arena.rs"]
pub mod arena;

use arena::{Arena, ArenaError, Handle, Pending};
use std::borrow::Borrow;
use std::hint::black_box;
use std::time::Instant;

type Payload = [u64; 4];
const BLOCK: usize = 2048;
const ROUNDS: usize = 384;
const SAMPLES: usize = 15;

fn ns_per_op(start: Instant, n: usize) -> f64 {
    start.elapsed().as_secs_f64() * 1e9 / n as f64
}

fn payload(seed: u64, i: usize) -> Payload {
    [seed, i as u64, seed ^ i as u64, seed.wrapping_add(i as u64)]
}

// Both variants have the same ownership, identity, admission and release checks.
// The boxed variant makes a separate allocation for each payload. Pass handles
// and payloads through optimization barriers to force real storage operations.
fn churn<T>(seed: u64, rounds: usize) -> (u64, f64)
where
    T: From<Payload> + Borrow<Payload> + std::fmt::Debug,
{
    let mut a = Arena::<T>::with_capacity(BLOCK).unwrap();
    let mut ids = Vec::with_capacity(BLOCK);
    let mut checksum = 0u64;
    let start = Instant::now();
    for r in 0..rounds {
        let s = seed.wrapping_add(r as u64);
        for i in 0..BLOCK {
            ids.push(a.try_insert(black_box(T::from(payload(s, i)))).unwrap());
        }
        // A stride coprime to the block size permutes the order of releases.
        let stride = (s as usize) | 1;
        for i in 0..BLOCK {
            let k = i.wrapping_mul(stride) % BLOCK;
            let v = black_box(a.remove(black_box(ids[k])).unwrap());
            checksum = checksum.wrapping_add(v.borrow()[2]);
        }
        ids.clear();
    }
    let ns = ns_per_op(start, rounds * BLOCK);
    assert!(a.is_empty());
    (checksum, ns)
}

fn contract(seed: u64, rounds: usize) -> f64 {
    let mut a = Arena::with_capacity(2).unwrap();
    let mut x = a.try_insert(payload(seed, 0)).unwrap();
    let n = rounds * BLOCK;
    let start = Instant::now();
    for i in 0..n {
        let y = a.try_insert(black_box(payload(seed, i))).unwrap();
        let (h, l, r) = a
            .replace_pair(black_box(x), black_box(y), payload(seed, i + 1))
            .unwrap();
        black_box((l, r));
        x = h;
    }
    let ns = ns_per_op(start, n);
    assert_eq!(a.remove(x), Ok(payload(seed, n)));
    assert!(a.is_empty());
    ns
}

fn dispatch(seed: u64, rounds: usize) -> f64 {
    let mut a = Arena::with_capacity(2 * BLOCK).unwrap();
    let mut queue = Pending::with_capacity(BLOCK).unwrap();
    let jobs: Vec<_> = (0..BLOCK)
        .map(|i| {
            (
                a.try_insert(payload(seed, i)).unwrap(),
                a.try_insert(payload(seed, !i)).unwrap(),
            )
        })
        .collect();
    let mut tickets = Vec::with_capacity(BLOCK);
    let n = rounds * BLOCK;
    let start = Instant::now();
    for r in 0..rounds {
        for &j in &jobs {
            tickets.push(queue.try_push(black_box(j)).unwrap());
        }
        assert_eq!(queue.try_push(jobs[0]), Err((ArenaError::Full, jobs[0])));
        let parity = (r ^ seed as usize) & 1;
        let stride = (seed as usize) | 1;
        for i in 0..BLOCK / 2 {
            let pos = i.wrapping_mul(stride) % (BLOCK / 2) * 2 + parity;
            assert_eq!(queue.cancel(black_box(tickets[pos])), Ok(jobs[pos]));
        }
        for &j in jobs.iter().skip(1 - parity).step_by(2) {
            assert_eq!(queue.pop(), Some(j));
        }
        tickets.clear();
    }
    let ns = ns_per_op(start, n);
    assert!(queue.is_empty());
    ns
}

fn setup() -> (f64, f64) {
    let mut t = 0.0;
    let mut d = 0.0;
    for _ in 0..256 {
        let t0 = Instant::now();
        let mut q = Pending::<(Handle, Handle)>::with_capacity(black_box(BLOCK)).unwrap();
        black_box(&mut q);
        t += ns_per_op(t0, 1);
        let d0 = Instant::now();
        drop(q);
        d += ns_per_op(d0, 1);
    }
    (t / 256.0, d / 256.0)
}

fn summary(name: &str, mut times: [f64; SAMPLES]) {
    times.sort_by(f64::total_cmp);
    let m = times[SAMPLES / 2];
    let mut delta = times.map(|s| (s - m).abs());
    delta.sort_by(f64::total_cmp);
    println!(
        "{name} median {m:.2} ns MAD {:.2} ns min {:.2} max {:.2}",
        delta[SAMPLES / 2],
        times[0],
        times[SAMPLES - 1]
    );
}

fn main() {
    println!("capacity {BLOCK}, rounds {ROUNDS}, samples {SAMPLES}");
    println!(
        "bytes inline={} boxed-slots={} queue={}",
        Arena::<Payload>::with_capacity(BLOCK)
            .unwrap()
            .backing_bytes(),
        Arena::<Box<Payload>>::with_capacity(BLOCK)
            .unwrap()
            .backing_bytes(),
        Pending::<(Handle, Handle)>::with_capacity(BLOCK)
            .unwrap()
            .backing_bytes()
    );
    let mut inline = [0.0; SAMPLES];
    let mut boxed = inline;
    let mut pairs = inline;
    let mut fifo = inline;
    let mut init = inline;
    let mut teardown = inline;
    let mut seed = 0x7531_cafe_d501_d3ecu64;
    for round in 0..=SAMPLES {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        let n = if round == 0 { 16 } else { ROUNDS };
        let (a, b) = if round % 2 == 0 {
            (churn::<Payload>(seed, n), churn::<Box<Payload>>(seed, n))
        } else {
            let b = churn::<Box<Payload>>(seed, n);
            (churn::<Payload>(seed, n), b)
        };
        let expected = (0..n)
            .flat_map(|r| (0..BLOCK).map(move |i| payload(seed.wrapping_add(r as u64), i)[2]))
            .fold(0u64, u64::wrapping_add);
        assert_eq!((a.0, b.0), (expected, expected));
        let p = contract(seed, n);
        let q = dispatch(seed, n);
        let (t, d) = setup();
        if round > 0 {
            inline[round - 1] = a.1;
            boxed[round - 1] = b.1;
            pairs[round - 1] = p;
            fifo[round - 1] = q;
            init[round - 1] = t;
            teardown[round - 1] = d;
            println!(
                "{round} {seed:016x} {expected:016x} {:.3} {:.3} {p:.3} {q:.3} {t:.2} {d:.2}",
                a.1, b.1
            );
        }
    }
    summary("inline", inline);
    summary("boxed", boxed);
    summary("insert+contract", pairs);
    summary("enqueue+cancel/pop", fifo);
    summary("initialize empty queue", init);
    summary("drop empty queue", teardown);
}
