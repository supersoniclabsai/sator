//! Ordered principal interactions. A fan is a compressed spine of binary
//! copy agents with one distinct leaf per occurrence in the remaining net.

use super::{remap, Function, Id, Inst, Op, Program, Ty, MAX_WORK};
use std::fmt::Write;

mod prepared;
pub use prepared::{Prepared, Worker};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Stats {
    pub interactions: usize,
    pub copies: usize,
    pub erasures: usize,
    pub binaries: usize,
    pub switches: usize,
    pub wires: usize,
    pub peak_live: usize,
}

#[derive(Clone, Copy)]
struct Fan {
    next: Id,
    end: Id,
}

impl Fan {
    fn leaf(&mut self) -> Result<Id, String> {
        if self.next >= self.end {
            return Err("producer has no remaining wire".into());
        }
        let id = self.next;
        self.next += 1;
        Ok(id)
    }

    fn partner<V>(self) -> Agent<V> {
        match self.end - self.next {
            0 => Agent::Erase,
            1 => Agent::Wire(self.next),
            _ => Agent::Copy(
                self.next,
                Fan {
                    next: self.next + 1,
                    end: self.end,
                },
            ),
        }
    }
}

// A value's peer at its principal port. A Wire is a connection to a future
// principal or auxiliary input. It is not itself a reduction.
enum Agent<V> {
    Wire(Id),
    Copy(Id, Fan),
    Erase,
    Binary(Op, Id),
    Right(Op, V),
    Switch(Id, Id),
}

pub(super) trait Domain {
    type Value: Copy;
    fn input(&self, i: Id) -> Self::Value;
    fn literal(&mut self, ty: Ty, word: u32) -> Self::Value;
    fn binary(&mut self, ty: Ty, op: Op, left: Self::Value, right: Self::Value) -> Self::Value;
    fn select(&mut self, c: Self::Value, y: Self::Value, n: Self::Value) -> Self::Value;
}

struct Words<'a>(&'a [u32]);

impl Domain for Words<'_> {
    type Value = u32;
    fn input(&self, i: Id) -> u32 {
        self.0[i]
    }
    fn literal(&mut self, _: Ty, word: u32) -> u32 {
        word
    }
    fn binary(&mut self, _: Ty, op: Op, x: u32, y: u32) -> u32 {
        op.eval(x, y)
    }
    fn select(&mut self, c: u32, y: u32, n: u32) -> u32 {
        if c == 1 {
            y
        } else {
            n
        }
    }
}

// No address escapes this invocation. A reader moves the value out of its
// slot. Producers publish to disjoint intervals which are never recycled.
struct Arena<V> {
    slots: Vec<Option<V>>,
    live: usize,
    stats: Stats,
}

impl<V> Arena<V> {
    fn new(wires: usize) -> Result<Self, String> {
        let mut slots = Vec::new();
        slots
            .try_reserve_exact(wires)
            .map_err(|_| "cannot allocate net wires")?;
        slots.resize_with(wires, || None);
        Ok(Self {
            slots,
            live: 0,
            stats: Stats {
                wires,
                ..Stats::default()
            },
        })
    }

    fn take(&mut self, id: Id) -> Result<V, String> {
        let v = self
            .slots
            .get_mut(id)
            .and_then(Option::take)
            .ok_or_else(|| format!("wire w{id} is empty"))?;
        self.live -= 1;
        Ok(v)
    }

    fn publish(&mut self, id: Id, v: V) -> Result<(), String> {
        let port = self.slots.get_mut(id).ok_or("wire outside arena")?;
        if port.is_some() {
            return Err(format!("wire w{id} already occupied"));
        }
        *port = Some(v);
        self.live += 1;
        self.stats.peak_live = self.stats.peak_live.max(self.live);
        Ok(())
    }
}

/// A checked plan for a call-free scalar method. Every invocation owns a new
/// set of ports. The immutable plan can be shared across worker threads.
pub struct Net<'a> {
    method: &'a Function,
    types: Vec<Ty>,
    gates: Vec<Inst>,
    fans: Vec<Fan>,
    wires: usize,
    result: Id,
}

impl<'a> Net<'a> {
    pub fn compile(method: &'a Function) -> Result<Self, String> {
        let size = method
            .params
            .len()
            .checked_add(method.body.len())
            .filter(|n| *n <= MAX_WORK)
            .ok_or("scalar net exceeded its value budget")?;
        // No available definitions implies that all calls must be resolved.
        let types = method.types(&Program::default())?;
        let mut counts = vec![0usize; size];
        counts[method.result] = 1;
        for inst in &method.body {
            remap(inst, |id| {
                counts[id] += 1;
                Ok(id)
            })?;
        }

        // Every gate has at most three consumed operands. With the checked
        // bound on values, 3 * size + 1 and all counters fit even on wasm32.
        let mut wires = 0;
        let fans: Vec<_> = counts
            .into_iter()
            .map(|count| {
                let next = wires;
                wires += count;
                Fan { next, end: wires }
            })
            .collect();
        let mut pending = fans.clone();
        let mut gates = Vec::with_capacity(method.body.len());
        for inst in &method.body {
            gates.push(remap(inst, |id| pending[id].leaf())?);
        }
        let result = pending[method.result].leaf()?;
        if pending.iter().any(|fan| fan.next != fan.end) {
            return Err("unconnected leaf in scalar net".into());
        }
        Ok(Self {
            method,
            types,
            gates,
            fans,
            wires,
            result,
        })
    }

    pub fn reduce(&self, args: &[u32]) -> Result<u32, String> {
        self.reduce_with_stats(args).map(|(result, _)| result)
    }

    pub fn reduce_with_stats(&self, args: &[u32]) -> Result<(u32, Stats), String> {
        self.method.check_args(args)?;
        self.run(&mut Words(args))
    }

    pub(super) fn run<D: Domain>(&self, d: &mut D) -> Result<(D::Value, Stats), String> {
        let mut arena = Arena::new(self.wires)?;
        let params = self.method.params.len();
        for (i, &fan) in self.fans.iter().enumerate() {
            let ty = self.types[i];
            let (mut word, mut peer) = if i < params {
                (d.input(i), fan.partner())
            } else {
                match self.gates[i - params] {
                    Inst::Word(x) => (d.literal(ty, x), fan.partner()),
                    Inst::Bit(b) => (d.literal(ty, u32::from(b)), fan.partner()),
                    Inst::Binary(op, a, b) => (arena.take(a)?, Agent::Binary(op, b)),
                    Inst::Select(c, y, n) => (arena.take(c)?, Agent::Switch(y, n)),
                    Inst::Call(..) => return Err("call survived net construction".into()),
                }
            };

            // Each interaction removes its principal pair. The local peer
            // holds the continuation, with the outgoing fan as its boundary.
            loop {
                match peer {
                    Agent::Wire(id) => {
                        arena.publish(id, word)?;
                        break;
                    }
                    Agent::Erase => {
                        arena.stats.erasures += 1;
                        break;
                    }
                    Agent::Copy(id, tail) => {
                        arena.stats.copies += 1;
                        arena.publish(id, word)?;
                        peer = tail.partner();
                    }
                    Agent::Binary(op, b) => {
                        peer = Agent::Right(op, word);
                        word = arena.take(b)?;
                    }
                    Agent::Right(op, left) => {
                        arena.stats.binaries += 1;
                        word = d.binary(ty, op, left, word);
                        peer = fan.partner();
                    }
                    Agent::Switch(y, n) => {
                        // Both inputs have been produced. The chosen value
                        // faces the fan and the losing input meets an eraser.
                        let yes = arena.take(y)?;
                        let no = arena.take(n)?;
                        arena.stats.switches += 1;
                        arena.stats.erasures += 1;
                        word = d.select(word, yes, no);
                        peer = fan.partner();
                    }
                }
            }
        }
        let value = arena.take(self.result)?;
        if arena.live != 0 {
            return Err("live wires remain at net exit".into());
        }
        let mut stats = arena.stats;
        stats.interactions = stats.copies + stats.erasures + 2 * stats.binaries + stats.switches;
        Ok((value, stats))
    }

    pub fn dump(&self) -> String {
        let mut text = format!("net {} -> {}\n", self.method.name, self.method.ret);
        let params = self.method.params.len();
        for (i, &fan) in self.fans.iter().enumerate() {
            let _ = write!(text, "  v{i} {} = ", self.types[i]);
            if i < params {
                let _ = writeln!(text, "input {i}");
            } else {
                let _ = match self.gates[i - params] {
                    Inst::Word(x) => writeln!(text, "word {x}"),
                    Inst::Bit(b) => writeln!(text, "bit {b}"),
                    Inst::Binary(op, a, b) => writeln!(text, "binary {op:?} w{a} then w{b}"),
                    Inst::Select(c, y, n) => writeln!(text, "switch w{c} w{y} w{n}"),
                    Inst::Call(..) => unreachable!("checked call-free net"),
                };
            }
            let mut source = format!("v{i}");
            if fan.next == fan.end {
                let _ = writeln!(text, "    erase {source}");
            }
            for w in fan.next..fan.end {
                if w + 1 == fan.end {
                    let _ = writeln!(text, "    wire {source} -> w{w}");
                } else {
                    let _ = writeln!(text, "    copy {source} -> w{w} t{w}");
                    source = format!("t{w}");
                }
            }
        }
        let _ = writeln!(text, "  return w{}", self.result);
        text
    }
}
