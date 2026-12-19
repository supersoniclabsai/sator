// Embedded in standalone executables. A nested map executes locally.
// Each mutable output chunk has one owner for the duration of the scope.
use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{Mutex, OnceLock};
use std::thread;

static WORKERS: OnceLock<usize> = OnceLock::new();
thread_local! {
    static LOCAL: Cell<bool> = const { Cell::new(false) };
    static BRANCHES: Cell<usize> = const { Cell::new(1) };
}

// A map lane has one slot. Each recursive subtree receives a disjoint
// share of its parent's budget, including the thread executing that child.
fn branch_budget() -> usize {
    if LOCAL.get() { BRANCHES.get() } else { *WORKERS.get().unwrap_or(&1) }
}

fn subtree<T>(slots: usize, task: impl FnOnce() -> T) -> T {
    struct Reset(usize);
    impl Drop for Reset {
        fn drop(&mut self) { BRANCHES.set(self.0); }
    }
    let _reset = Reset(BRANCHES.replace(slots));
    local(task)
}

fn fork_join<T: Send>(left: impl FnOnce() -> T, right: impl FnOnce() -> T + Send) -> (T, T) {
    let slots = branch_budget();
    if slots <= 1 {
        return (left(), right());
    }
    thread::scope(|scope| {
        let child = scope.spawn(|| subtree(slots / 2, right));
        let a = subtree(slots - slots / 2, left);
        let b = child.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        (a, b)
    })
}

fn workers() -> Result<usize, &'static str> {
    match std::env::var_os("ROTAS_THREADS") {
        None => Ok(thread::available_parallelism().map_or(1, |n| n.get().min(256))),
        Some(v) => v
            .to_str()
            .and_then(|s| s.parse::<usize>().ok())
            .filter(|n| (1..=256).contains(n))
            .ok_or("ROTAS_THREADS must be an integer from 1 to 256"),
    }
}

// Skip thread creation for short, bounded, straight-line computations.
// A small row count alone says nothing about the cost of a row.
fn team(count: usize, cheap: bool) -> usize {
    if LOCAL.get() || count <= 1 {
        return 1;
    }
    let available = *WORKERS.get().unwrap_or(&1);
    if cheap {
        available.min((count / 16_384).max(1))
    } else {
        available.min(count)
    }
}

// Both the caller and scoped workers participate. Restore the caller's
// state even if a bounds check or a child worker fails.
fn local<T>(task: impl FnOnce() -> T) -> T {
    struct Reset(bool);
    impl Drop for Reset {
        fn drop(&mut self) {
            LOCAL.set(self.0);
        }
    }
    let _reset = Reset(LOCAL.replace(true));
    task()
}

fn map<T, F>(count: u32, cheap: bool, work: F) -> Vec<T>
where
    T: Default + Clone + Send,
    F: Fn(u32) -> T + Sync,
{
    let workers = team(count as usize, cheap);
    if workers == 1 {
        return (0..count).map(work).collect();
    }
    let mut out = vec![T::default(); count as usize];
    parallel_fill(&mut out, workers, cheap, work);
    out
}

fn parallel_fill<T: Send>(
    out: &mut [T],
    workers: usize,
    cheap: bool,
    work: impl Fn(u32) -> T + Sync,
) {
    // Chunk ownership transfers under the lock. No lane runs under it.
    let grain = out
        .len()
        .div_ceil(if cheap { workers } else { workers * 32 });
    let pending = Mutex::new(out.chunks_mut(grain).enumerate());
    let consume = || loop {
        let item = pending.lock().expect("kernel queue poisoned").next();
        let Some((i, part)) = item else { break };
        let base = i * grain;
        for (j, slot) in part.iter_mut().enumerate() {
            *slot = work((base + j) as u32);
        }
    };
    thread::scope(|scope| {
        for _ in 1..workers {
            scope.spawn(|| local(consume));
        }
        local(consume);
    });
}

// Four lanes have independent state but identical loop bounds.
// A short tail always uses the original scalar function.
fn map4<T: Clone + Default + Send>(
    count: u32,
    scalar: impl Fn(u32) -> T,
    packed: impl Fn(u32) -> [T; 4] + Sync,
) -> Vec<T> {
    let mut out = map(count / 4, false, |g| packed(g * 4)).into_flattened();
    out.reserve_exact((count % 4) as usize);
    out.extend((count - count % 4..count).map(scalar));
    out
}

// A loop owns its slot. Only the charge for idle capacity is shared.
// A lost reservation simply drops the vector at the end of the iteration.
const MAX_IDLE_WORDS: usize = 1 << 24;
static IDLE_WORDS: AtomicUsize = AtomicUsize::new(0);

#[derive(Default)]
struct MapSlot(Vec<u32>);

impl MapSlot {
    fn take(&mut self) -> Vec<u32> {
        let out = std::mem::take(&mut self.0);
        if out.capacity() != 0 {
            IDLE_WORDS.fetch_sub(out.capacity(), Relaxed);
        }
        out
    }

    fn save(&mut self, out: Vec<u32>) {
        debug_assert_eq!(self.0.capacity(), 0);
        let cap = out.capacity();
        if !(16_384..=MAX_IDLE_WORDS).contains(&cap) {
            return;
        }
        let used = IDLE_WORDS.load(Relaxed);
        if used <= MAX_IDLE_WORDS - cap
            && IDLE_WORDS
                .compare_exchange(used, used + cap, Relaxed, Relaxed)
                .is_ok()
        {
            self.0 = out;
        }
    }

    fn fill(&mut self, count: u32, cheap: bool, work: impl Fn(u32) -> u32 + Sync) -> Vec<u32> {
        let mut out = self.take();
        if out.len() != count as usize {
            drop(out);
            return map(count, cheap, work);
        }
        let workers = team(out.len(), cheap);
        if workers == 1 {
            for (i, slot) in out.iter_mut().enumerate() {
                *slot = work(i as u32);
            }
        } else {
            parallel_fill(&mut out, workers, cheap, work);
        }
        out
    }
}

impl Drop for MapSlot {
    fn drop(&mut self) {
        drop(self.take());
    }
}

fn sum(count: u32, cheap: bool, work: impl Fn(u32) -> u32 + Sync) -> u32 {
    let n = count as usize;
    let workers = team(n, cheap);
    if workers == 1 {
        return (0..count).map(work).fold(0u32, u32::wrapping_add);
    }
    let grain = n.div_ceil(if cheap { workers } else { workers * 32 });
    let chunks = n.div_ceil(grain);
    // At most 32 claims per worker on average, plus one final empty claim.
    let next = AtomicUsize::new(0);
    let consume = || {
        let mut total = 0u32;
        loop {
            let chunk = next.fetch_add(1, Relaxed);
            if chunk >= chunks {
                return total;
            }
            let start = chunk * grain;
            let end = start.saturating_add(grain).min(n);
            total = (start as u32..end as u32)
                .map(&work)
                .fold(total, u32::wrapping_add);
        }
    };
    thread::scope(|scope| {
        let mut tasks = Vec::with_capacity(workers - 1);
        for _ in 1..workers {
            tasks.push(scope.spawn(|| local(consume)));
        }
        let mut total = local(consume);
        for task in tasks {
            total = total.wrapping_add(task.join().expect("kernel worker failed"));
        }
        total
    })
}

// The emitter calls these helpers only for f32 and f64. A strict comparison
// keeps the left operand on a tie or a right NaN unless the left is also NaN.
fn minimum<T: PartialOrd + Copy>(a: T, b: T) -> T {
    if a.partial_cmp(&a).is_none() || a > b {
        b
    } else {
        a
    }
}

fn maximum<T: PartialOrd + Copy>(a: T, b: T) -> T {
    if a.partial_cmp(&a).is_none() || a < b {
        b
    } else {
        a
    }
}

fn bits64(f: f64) -> u64 {
    if f.is_nan() { 0x7ff8000000000000 } else { f.to_bits() }
}

fn bits(f: f32) -> u32 {
    if f.is_nan() {
        0x7fc00000
    } else {
        f.to_bits()
    }
}

fn arg(it: &mut impl Iterator<Item = std::ffi::OsString>) -> Result<String, &'static str> {
    it.next()
        .ok_or("missing kernel input")?
        .into_string()
        .map_err(|_| "invalid kernel input")
}

fn main() -> std::process::ExitCode {
    use std::io::Write;
    match run() {
        Ok(answer) if answer.is_empty() => std::process::ExitCode::SUCCESS,
        Ok(answer) if writeln!(std::io::stdout().lock(), "{answer}").is_ok() => {
            std::process::ExitCode::SUCCESS
        }
        Ok(_) => std::process::ExitCode::FAILURE,
        Err(message) => {
            let _ = writeln!(std::io::stderr().lock(), "{message}");
            std::process::ExitCode::FAILURE
        }
    }
}
