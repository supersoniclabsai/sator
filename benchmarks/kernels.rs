use std::{env, thread};

fn dot(group: u32, steps: u32, seed: u32) -> u32 {
    let mut total = 0u32;
    for lane in 0..64 {
        let row = (group.wrapping_mul(64) + lane) & 65535;
        let a = (row * 37).wrapping_add(seed);
        let b = (row * 13) ^ (seed >> 16);
        let mut score = 0u32;
        for j in 0..steps {
            let x = (a.wrapping_add(j.wrapping_mul(109)) >> 3) & 255;
            let y = b.wrapping_add(j.wrapping_mul(47)) & 255;
            score = score.wrapping_add(x * y);
        }
        total = total.wrapping_add(score.wrapping_mul(2 * row + 1));
    }
    total
}

fn nearest(group: u32, steps: u32, seed: u32) -> u32 {
    let mut total = 0u32;
    for lane in 0..64 {
        let row = (group.wrapping_mul(64) + lane) & 65535;
        let x = (row * 37).wrapping_add(seed) & 4095;
        let y = (((row * 83) >> 4) ^ (seed >> 16)) & 4095;
        let mut best = u32::MAX;
        for j in 0..steps {
            let dx = x.wrapping_sub(j.wrapping_mul(113).wrapping_add(seed >> 8) & 4095);
            let dy = y.wrapping_sub(j.wrapping_mul(67).wrapping_add(seed) & 4095);
            best = best.min(dx.wrapping_mul(dx) + dy.wrapping_mul(dy));
        }
        total = total.wrapping_add(best.wrapping_mul(2 * row + 1));
    }
    total
}

fn spring(group: u32, steps: u32, seed: u32) -> u32 {
    let mut total = 0u32;
    for lane in 0..64 {
        let row = (group.wrapping_mul(64) + lane) & 65535;
        let mut x = ((row * 17).wrapping_add(seed) & 65535) as f32 / 32768.0 - 1.0;
        let mut v = (((row * 29) ^ (seed >> 16)) & 255) as f32 / 4096.0 - 0.03125;
        for _ in 0..steps {
            v = (v - x * 0.015625) * 0.99609375;
            x += v;
        }
        total = total.wrapping_add(x.to_bits().wrapping_mul(2 * row + 1));
    }
    total
}

fn main() {
    let args: Vec<_> = env::args().collect();
    assert_eq!(args.len(), 5);
    let work: fn(u32, u32, u32) -> u32 = match args[1].as_str() {
        "dot" => dot,
        "nearest" => nearest,
        "spring" => spring,
        _ => panic!("unknown case"),
    };
    let groups: u32 = args[2].parse().unwrap();
    let steps: u32 = args[3].parse().unwrap();
    let seed: u32 = args[4].parse().unwrap();
    let workers: u32 = env::var("ROTAS_THREADS").unwrap().parse().unwrap();
    assert!((1..=256).contains(&workers));
    let boundary = |k| (groups as u64 * k as u64 / workers as u64) as u32;
    let partial = |k| {
        (boundary(k)..boundary(k + 1))
            .map(|g| work(g, steps, seed))
            .fold(0u32, u32::wrapping_add)
    };
    let total = thread::scope(|scope| {
        let threads: Vec<_> = (1..workers)
            .map(|k| scope.spawn(move || partial(k)))
            .collect();
        threads
            .into_iter()
            .fold(partial(0), |acc, h| acc.wrapping_add(h.join().unwrap()))
    });
    println!("{total}");
}
