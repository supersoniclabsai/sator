// Partition the whole domain before adding partial sums modulo 2^64.
// Worker counts are bounded by 256 and the offset product fits in u64.
fn sum64(count: u32, cheap: bool, work: impl Fn(u32) -> u64 + Sync) -> u64 {
    let workers = team(count as usize, cheap);
    if workers == 1 {
        return (0..count).map(work).fold(0u64, u64::wrapping_add);
    }
    let part = |k: usize| {
        let edge = |i: usize| (u64::from(count) * i as u64 / workers as u64) as u32;
        (edge(k)..edge(k + 1))
            .map(&work)
            .fold(0u64, u64::wrapping_add)
    };
    thread::scope(|scope| {
        let mut tasks = Vec::with_capacity(workers - 1);
        for k in 1..workers {
            let run = &part;
            tasks.push(scope.spawn(move || local(|| run(k))));
        }
        let mut result = local(|| part(0));
        for task in tasks {
            result = result.wrapping_add(task.join().expect("kernel worker failed"));
        }
        result
    })
}
