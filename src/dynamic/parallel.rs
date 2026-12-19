//! CPU scheduler embedded verbatim in native programs. Each root below
//! the cut owns one stack. See proof/ForkExecution.lean.
use super::runtime::{Limits, Result, MAX_ARITY};
use std::thread;

const WIDTH: usize = 16;
const DEPTH: usize = 24;
const PROBE: usize = 384;
const LOCAL_WORDS: usize = 32;
const FUEL: &str = "net interaction limit exhausted";
const SPACE: &str = "net node limit exhausted during call";

#[derive(Clone, Copy)]
pub(super) struct Shape {
    pub inputs: usize,
    pub calls: usize,
    pub tail: bool,
    pub nodes: usize,
    pub wires: usize,
    pub cost: usize,
}

#[derive(Clone, Copy, Default)]
pub(super) struct Query {
    pub id: usize,
    pub out: usize,
    pub args: [u32; MAX_ARITY],
}

// All code implementations come from the checked, closed plan. Definition
// zero is its entry. The generated code never embeds user-supplied names.
pub(super) trait Code: Sync {
    // Generated initializers specialize each wire index. Interpreted
    // instructions retain the ordinary vector path.
    const LOCAL_FRAMES: bool = false;
    fn max_nodes(&self) -> usize;
    fn bool_mask(&self) -> usize;
    fn shape(&self, id: usize) -> Shape;
    fn init(&self, id: usize, words: &mut [u32]);
    fn child(&self, id: usize, site: usize, words: &[u32]) -> Query;
    fn finish(&self, id: usize, words: &mut [u32]) -> u32;
}

fn space<T>(count: usize) -> Result<Vec<T>> {
    let mut v = Vec::new();
    v.try_reserve_exact(count)
        .map_err(|_| "unable to reserve parallel net storage")?;
    Ok(v)
}

#[inline(always)]
fn initialize(code: &impl Code, q: &Query, shape: Shape, local: &mut [u32]) {
    local[..shape.inputs].copy_from_slice(&q.args[..shape.inputs]);
    code.init(q.id, local);
}

fn prepare(code: &impl Code, q: Query, shape: Shape, words: &mut Vec<u32>) -> usize {
    let start = words.len();
    words.resize(start + shape.wires, 0);
    initialize(code, &q, shape, &mut words[start..]);
    start
}

struct Parent {
    id: usize,
    start: usize,
    base: usize,
    count: usize,
}

struct Layer {
    parents: Vec<Parent>,
    words: Vec<u32>,
}

impl Layer {
    fn join(mut self, code: &impl Code, answers: &[u32]) -> Result<Vec<u32>> {
        let mut out = space(self.parents.len())?;
        for parent in self.parents {
            let local = &mut self.words[parent.start..];
            for site in 0..parent.count {
                let dest = code.child(parent.id, site, local).out;
                local[dest] = answers[parent.base + site];
            }
            out.push(code.finish(parent.id, local));
        }
        Ok(out)
    }
}

struct Frontier {
    jobs: Vec<Query>,
    layers: Vec<Layer>,
    held: usize,
}

impl Frontier {
    fn open(code: &impl Code, root: Query, nodes: usize, fuel: &mut usize) -> Result<Self> {
        let mut jobs = vec![root];
        let mut layers = space(DEPTH)?;
        let mut held = 1; // External output.
        let reserve = 16 * code.max_nodes();
        for _ in 0..DEPTH {
            let mut needed = 0;
            let mut next = 0;
            for q in &jobs {
                let shape = code.shape(q.id);
                needed += shape.nodes;
                next += shape.calls;
            }
            if next == 0 || next > WIDTH || needed + reserve * next > nodes - held {
                break;
            }
            let mut children = space(next)?;
            let mut layer = Layer {
                parents: space(jobs.len())?,
                words: space(2 * needed)?,
            };
            held += needed;
            for q in jobs {
                let shape = code.shape(q.id);
                *fuel = fuel.checked_sub(shape.cost).ok_or(FUEL)?;
                let start = prepare(code, q, shape, &mut layer.words);
                layer.parents.push(Parent {
                    id: q.id,
                    start,
                    base: children.len(),
                    count: shape.calls,
                });
                for site in 0..shape.calls {
                    children.push(code.child(q.id, site, &layer.words[start..]));
                }
            }
            layers.push(layer);
            jobs = children;
        }
        Ok(Self { jobs, layers, held })
    }
}

struct Return {
    id: usize,
    out: usize,
    start: usize,
    next: usize,
    calls: usize,
    nodes: usize,
}

// Keep the frequently written counters and pending query of one lane off
// its neighbors' cache lines. Only the header gets additional padding.
#[repr(align(128))]
struct Lane {
    // The root, or the child of a tail frame whose words were released.
    pending: Option<Query>,
    stack: Vec<Return>,
    words: Vec<u32>,
    capacity: usize,
    used: usize,
    answer: Option<u32>,
}

impl Lane {
    fn new(root: Query, capacity: usize) -> Result<Self> {
        Ok(Self {
            pending: Some(root),
            stack: space(capacity)?,
            words: space(2 * capacity)?,
            capacity,
            used: 0,
            answer: None,
        })
    }

    #[inline(always)]
    fn deliver(&mut self, dest: usize, value: u32) {
        if let Some(parent) = self.stack.last() {
            self.words[parent.start + dest] = value;
        } else {
            self.answer = Some(value);
        }
    }

    #[inline(always)]
    fn transient(&mut self, code: &impl Code, q: &Query, shape: Shape) {
        let mut temporary = [0; LOCAL_WORDS];
        let local = &mut temporary[..shape.wires];
        initialize(code, q, shape, local);
        if shape.tail {
            let mut child = code.child(q.id, 0, local);
            child.out = q.out;
            self.pending = Some(child);
        } else {
            self.deliver(q.out, code.finish(q.id, local));
        }
        self.used -= shape.nodes;
    }

    // A paused lane owns its pending query and all retained frames.
    // Resuming a forwarded call leaves the sibling counter untouched.
    fn advance<C: Code>(&mut self, code: &C, credit: &mut usize) -> Result<()> {
        while self.answer.is_none() {
            let q = if let Some(q) = self.pending {
                q
            } else {
                let top = self.stack.last().expect("active continuation");
                if top.next == top.calls {
                    let v = code.finish(top.id, &mut self.words[top.start..]);
                    self.words.truncate(top.start);
                    self.used -= top.nodes;
                    let dest = top.out;
                    self.stack.pop();
                    self.deliver(dest, v);
                    continue;
                }
                code.child(top.id, top.next, &self.words[top.start..])
            };
            let shape = code.shape(q.id);
            if shape.cost > *credit {
                break;
            }
            if shape.nodes > self.capacity - self.used {
                return Err(SPACE.into());
            }
            *credit -= shape.cost;
            self.used += shape.nodes;
            if self.pending.take().is_none() {
                self.stack.last_mut().expect("active continuation").next += 1;
            }
            // A leaf returns a word and a tail transfers an owned query.
            // Neither needs these wires at the next yield. See TransientFrames.
            if C::LOCAL_FRAMES && shape.wires <= LOCAL_WORDS && (shape.tail || shape.calls == 0) {
                self.transient(code, &q, shape);
                continue;
            }
            let start = prepare(code, q, shape, &mut self.words);
            if shape.tail {
                let mut child = code.child(q.id, 0, &self.words[start..]);
                child.out = q.out;
                self.pending = Some(child);
                self.words.truncate(start);
                self.used -= shape.nodes;
            } else if shape.calls == 0 {
                let v = code.finish(q.id, &mut self.words[start..]);
                self.words.truncate(start);
                self.used -= shape.nodes;
                self.deliver(q.out, v);
            } else {
                self.stack.push(Return {
                    id: q.id,
                    out: q.out,
                    start,
                    next: 0,
                    calls: shape.calls,
                    nodes: shape.nodes,
                });
            }
        }
        Ok(())
    }
}

fn batch(code: &impl Code, jobs: Vec<&mut Lane>, credit: usize) -> Result<usize> {
    let mut spent = 0;
    for job in jobs {
        let mut left = credit;
        job.advance(code, &mut left)?;
        spent += credit - left;
    }
    Ok(spent)
}

// Alternate direction so the first and last siblings in a row do not
// always land on the same workers. Return slots stay in source order.
fn route(index: usize, workers: usize) -> usize {
    let column = index % workers;
    if (index / workers) & 1 == 0 {
        column
    } else {
        workers - column - 1
    }
}

fn team(code: &impl Code, jobs: Vec<&mut Lane>, count: usize, credit: usize) -> Result<usize> {
    let mut groups = (0..count).map(|_| Vec::new()).collect::<Vec<_>>();
    for (i, lane) in jobs.into_iter().enumerate() {
        groups[route(i, count)].push(lane);
    }
    thread::scope(|scope| {
        let mut handles = Vec::with_capacity(count - 1);
        let caller = groups.pop().expect("nonempty team");
        for group in groups {
            let handle = thread::Builder::new()
                .spawn_scoped(scope, move || batch(code, group, credit))
                .map_err(|_| "cannot start parallel net worker")?;
            handles.push(handle);
        }
        let mut spent = batch(code, caller, credit)?;
        for handle in handles {
            spent += handle.join().map_err(|_| "parallel net worker failed")??;
        }
        Ok(spent)
    })
}

pub(super) struct Answer {
    pub value: u32,
    pub interactions: usize,
    pub workers: usize,
    pub frontier: usize,
}

pub(super) fn execute(
    code: &impl Code,
    args: &[u32],
    limits: Limits,
    workers: usize,
) -> Result<Answer> {
    let entry = code.shape(0);
    if args.len() != entry.inputs {
        return Err(format!("entry expects {} arguments", entry.inputs));
    }
    let mask = code.bool_mask();
    let mut root = Query::default();
    for (i, &arg) in args.iter().enumerate() {
        if mask & (1 << i) != 0 && arg > 1 {
            return Err("expected Bool encoded as 0 or 1".into());
        }
        root.args[i] = arg;
    }
    if entry.nodes >= limits.nodes {
        return Err("net node limit exhausted at entry".into());
    }
    let mut fuel = limits.steps.checked_sub(1).ok_or(FUEL)?;
    let front = Frontier::open(code, root, limits.nodes, &mut fuel)?;
    let width = front.jobs.len();
    let per_lane = (limits.nodes - front.held) / width;
    let mut lanes = space(width)?;
    for q in front.jobs {
        lanes.push(Lane::new(q, per_lane)?);
    }
    let mut count = 1;
    if workers > 1 && width > 1 {
        let probe = PROBE.min(fuel / width);
        for lane in &mut lanes {
            let mut left = probe;
            lane.advance(code, &mut left)?;
            fuel -= probe - left;
        }
        let live = lanes
            .iter_mut()
            .filter(|x| x.answer.is_none())
            .collect::<Vec<_>>();
        if live.len() > 1 && fuel >= live.len() {
            count = workers.min(live.len());
            let credit = fuel / live.len();
            fuel -= team(code, live, count, credit)?;
        }
    }
    // Reclaim the unused step allowances, including the division remainder.
    // An expensive subtree can now spend all remaining credit in call order.
    let mut values = space(width)?;
    for mut lane in lanes {
        lane.advance(code, &mut fuel)?;
        values.push(lane.answer.ok_or(FUEL)?);
    }
    for layer in front.layers.into_iter().rev() {
        values = layer.join(code, &values)?;
    }
    Ok(Answer {
        value: values[0],
        workers: count,
        frontier: width,
        interactions: limits.steps - fuel,
    })
}

pub(super) fn run(code: &impl Code, args: &[u32], limits: Limits) -> Result<u32> {
    let workers = match std::env::var_os("ROTAS_THREADS") {
        None => thread::available_parallelism().map_or(1, |n| n.get().min(256)),
        Some(s) => s
            .to_str()
            .and_then(|s| s.parse::<usize>().ok())
            .filter(|n| (1..=256).contains(n))
            .ok_or("ROTAS_THREADS must be an integer from 1 to 256")?,
    };
    let desired = if cfg!(target_family = "wasm") {
        1
    } else {
        workers
    };
    let answer = execute(code, args, limits, desired)?;
    if std::env::var_os("ROTAS_NET_CPU_STATS").is_some_and(|v| v == "1") {
        eprintln!(
            "recursive CPU workers={} frontier={} interactions={}",
            answer.workers, answer.frontier, answer.interactions
        );
    }
    Ok(answer.value)
}

#[cfg(test)]
mod tests {
    use super::*;

    // A retained parent calls a tail frame that forwards all its arguments
    // to a leaf. Its second child is a nullary leaf.
    struct Frames(usize);

    impl Code for Frames {
        const LOCAL_FRAMES: bool = true;

        fn max_nodes(&self) -> usize {
            self.0
        }
        fn bool_mask(&self) -> usize {
            0
        }
        fn shape(&self, id: usize) -> Shape {
            let width = if id == 0 { 2 } else { self.0 };
            Shape {
                inputs: if matches!(id, 1 | 2) { MAX_ARITY } else { 0 },
                calls: [2, 1, 0, 0][id],
                tail: id == 1,
                nodes: width,
                wires: width,
                cost: [2, 3, 5, 7][id],
            }
        }
        fn init(&self, id: usize, w: &mut [u32]) {
            let shape = self.shape(id);
            assert_eq!(w.len(), shape.wires);
            for (i, value) in w[..shape.inputs].iter().enumerate() {
                assert_eq!(*value, i as u32 + 1);
            }
            assert!(w[shape.inputs..].iter().all(|&v| v == 0));
            if id != 0 {
                w[shape.wires - 1] = 50 + id as u32;
            }
        }
        fn child(&self, id: usize, site: usize, w: &[u32]) -> Query {
            match (id, site) {
                (0, 0) => Query {
                    id: 1,
                    out: 1,
                    args: std::array::from_fn(|i| i as u32 + 1),
                },
                (1, 0) => {
                    assert_eq!(w[self.0 - 1], 51);
                    Query {
                        id: 2,
                        out: self.0 - 1,
                        args: w[..MAX_ARITY].try_into().unwrap(),
                    }
                }
                (0, 1) => Query {
                    id: 3,
                    ..Query::default()
                },
                _ => unreachable!(),
            }
        }
        fn finish(&self, id: usize, w: &mut [u32]) -> u32 {
            match id {
                0 => w[0] - w[1],
                2 | 3 => w[self.0 - 1],
                _ => unreachable!(),
            }
        }
    }

    #[test]
    fn leaf_and_forwarded_wires_expire_before_yield() {
        for width in [LOCAL_WORDS - 1, LOCAL_WORDS, LOCAL_WORDS + 1, 1024] {
            let plan = Frames(width);
            let mut lane = Lane::new(Query::default(), width + 2).unwrap();
            let mut credit = 5;
            lane.advance(&plan, &mut credit).unwrap();
            assert_eq!((credit, lane.used), (0, 2));
            assert_eq!(lane.words, [0, 0]);
            assert_eq!(lane.stack[0].next, 1);
            let child = lane.pending.unwrap();
            assert_eq!((child.id, child.out), (2, 1));

            credit = 5;
            lane.advance(&plan, &mut credit).unwrap();
            assert_eq!((credit, lane.used), (0, 2));
            assert!(lane.pending.is_none());
            assert_eq!(lane.stack[0].next, 1);
            assert_eq!(lane.words, [0, 52]);

            credit = 7;
            lane.advance(&plan, &mut credit).unwrap();
            assert_eq!((credit, lane.used, lane.answer), (0, 0, Some(1)));
            assert!(lane.stack.is_empty() && lane.words.is_empty());
        }
    }

    #[test]
    fn fuel_yield_precedes_a_transient_node_error() {
        for width in [LOCAL_WORDS, LOCAL_WORDS + 1] {
            let plan = Frames(width);
            let mut lane = Lane::new(Query::default(), width + 1).unwrap();
            let mut credit = 4;
            lane.advance(&plan, &mut credit).unwrap();
            assert_eq!((credit, lane.used), (2, 2));
            assert_eq!(lane.stack[0].next, 0);
            credit += 1;
            assert_eq!(lane.advance(&plan, &mut credit).unwrap_err(), SPACE);
            assert_eq!((credit, lane.used), (3, 2));
            assert_eq!(lane.stack[0].next, 0);
            assert_eq!(lane.words, [0, 0]);
            assert!(lane.answer.is_none());
        }
    }

    #[test]
    fn partial_rows_keep_workers_isolated_and_return_slots_unique() {
        assert_eq!(std::mem::align_of::<Lane>(), 128);
        assert_eq!(std::mem::size_of::<Lane>() % 128, 0);
        for jobs in 1..=WIDTH {
            for workers in 1..=jobs {
                let mut counts = vec![0; workers];
                for i in 0..jobs {
                    let row = i / workers;
                    let worker = route(i, workers);
                    assert_eq!(counts[worker], row);
                    assert_eq!(row * workers + route(row * workers + worker, workers), i);
                    counts[worker] += 1;
                }
                assert!(counts
                    .iter()
                    .all(|&n| n >= jobs / workers && n <= jobs.div_ceil(workers)));
            }
        }
    }
}
