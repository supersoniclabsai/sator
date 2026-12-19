// Embedded in standalone checked programs with at least one row loop.
// See proof/IndexedDispatch.lean and proof/IndexedSchedule.lean.
struct Workers {
    limit: usize,
    stats: bool,
}

impl Workers {
    fn configured() -> Result<Self> {
        let limit = match std::env::var_os("ROTAS_THREADS") {
            None => std::thread::available_parallelism().map_or(1, |n| n.get().min(256)),
            Some(s) => s
                .to_str()
                .and_then(|value| value.parse::<usize>().ok())
                .filter(|n| (1..=256).contains(n))
                .ok_or("ROTAS_THREADS must be an integer from 1 to 256")?,
        };
        Ok(Self {
            limit,
            stats: std::env::var_os("ROTAS_CHECKED_STATS").is_some_and(|s| s == "1"),
        })
    }

    // A checked store contains at most 2^20 cells and a sweep costs at
    // most 2^16 units per row. Avoid multiplying in a 32-bit usize.
    fn slots(&self, rows: usize, cost: u64) -> usize {
        let work = (rows as u64 * cost) / 1_500_000;
        self.limit.min(rows).min(work as usize).max(1)
    }

    fn sweep<const K: usize>(
        &self,
        rows: &mut [[u64; K]],
        sweeps: usize,
        cost: u64,
        body: impl Fn(&mut [u64; K]) + Sync,
    ) -> Result<()> {
        let n = rows.len();
        let slots = self.slots(n, cost);
        let actual = if slots == 1 {
            rows.iter_mut().for_each(body);
            usize::from(n > 0)
        } else {
            let grain = n.div_ceil(slots);
            let mut parts = rows.chunks_mut(grain);
            let caller = parts.next().ok_or("missing caller rows")?;
            let count = 1 + parts.len();
            let body = &body;
            std::thread::scope(|scope| {
                let mut jobs = Vec::new();
                jobs.try_reserve_exact(count - 1)
                    .map_err(|_| "cannot allocate worker handles")?;
                let mut result = Ok(());
                for part in parts {
                    let task = std::thread::Builder::new()
                        .spawn_scoped(scope, move || part.iter_mut().for_each(body));
                    match task {
                        Ok(handle) => jobs.push(handle),
                        Err(_) => {
                            result = Err("cannot start row worker");
                            break;
                        }
                    }
                }
                if result.is_ok() {
                    caller.iter_mut().for_each(body);
                }
                // Join every launched worker. A partial update is private.
                // Retrying a pass could apply some of its stores twice.
                for job in jobs {
                    if job.join().is_err() {
                        result = Err("row worker failed");
                    }
                }
                result
            })?;
            count
        };
        if self.stats {
            let _ = writeln!(
                std::io::stderr().lock(),
                "checked rows={n} sweeps={sweeps} cost={cost} workers={actual}"
            );
        }
        Ok(())
    }
}
