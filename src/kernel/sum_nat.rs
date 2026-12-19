// No intermediate truncation. See NaturalInduction.combine.
fn sum_nat(count: u32, cheap: bool, work: impl Fn(u32) -> Nat + Sync) -> Nat {
    let n = team(count as usize, cheap);
    let part = |k: usize| {
        let edge = |i: usize| (u64::from(count) * i as u64 / n as u64) as u32;
        (edge(k)..edge(k + 1))
            .map(&work)
            .fold(Nat::default(), std::ops::Add::add)
    };
    if n == 1 {
        return part(0);
    }
    thread::scope(|scope| {
        let mut threads = Vec::with_capacity(n - 1);
        for k in 1..n {
            let run = &part;
            threads.push(scope.spawn(move || local(|| run(k))));
        }
        let mut value = local(|| part(0));
        for thread in threads {
            value = value + thread.join().expect("kernel worker failed");
        }
        value
    })
}
