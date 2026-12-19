//! Repeated reductions of an immutable scalar plan. Refer to
//! proof/Scratch.lean for the value relation, last-use rule and batch split.

use super::{Fan, Function, Inst, Net, Op};
use std::mem::size_of;

type Result<T> = std::result::Result<T, String>;

// MAX_WORK bounds the number of producers, with at most three leaf inputs
// per producer. u32 covers all logical wires, physical slots and read counts.
struct Layout {
    wires: Vec<u32>,
    reads: Vec<u32>,
    free: Vec<u32>,
}

impl Layout {
    fn read(&mut self, wire: usize) -> Result<u32> {
        let &slot = self.wires.get(wire).ok_or("unpublished net wire")?;
        let uses = &mut self.reads[slot as usize];
        *uses = uses.checked_sub(1).ok_or("net wire already consumed")?;
        if *uses == 0 {
            self.free.push(slot);
        }
        Ok(slot)
    }

    fn publish(&mut self, fan: Fan) -> Result<Option<u32>> {
        if self.wires.len() != fan.next {
            return Err("non-contiguous wire interval".into());
        }
        let count = fan.end - fan.next;
        if count == 0 {
            return Ok(None);
        }
        let slot = match self.free.pop() {
            Some(id) => id,
            None => {
                self.reads.push(0);
                (self.reads.len() - 1) as u32
            }
        };
        let reads = &mut self.reads[slot as usize];
        if *reads != 0 {
            return Err("attempt to overwrite a live net input".into());
        }
        *reads = count as u32;
        // Each demand is still a distinct leaf with one consumer. Because
        // this plan contains pure words only, their storage can be shared.
        self.wires.resize(fan.end, slot);
        Ok(Some(slot))
    }
}

enum Action {
    Input(u32),
    Const(u32),
    Binary(Op, u32, u32),
    Select(u32, u32, u32),
}

struct Write {
    dst: u32,
    action: Action,
}

/// A compact schedule for repeated execution. It borrows the original method,
/// so the temporary interaction plan can be released after preparation.
pub struct Prepared<'a> {
    method: &'a Function,
    code: Vec<Write>,
    result: usize,
    words: usize,
}

/// A reusable frame local to one caller. No state is shared between frames.
pub struct Worker<'a> {
    plan: &'a Prepared<'a>,
    frame: Vec<u32>,
}

fn reserve<T>(n: usize) -> Result<Vec<T>> {
    let mut items = Vec::new();
    items
        .try_reserve_exact(n)
        .map_err(|_| "cannot allocate net storage")?;
    Ok(items)
}

impl<'a> Net<'a> {
    /// Make a compact schedule from the same gate and fan numbering used by
    /// the direct reducer. No reference to temporary arena state escapes.
    pub fn prepare(&self) -> Result<Prepared<'a>> {
        let params = self.method.params.len();
        let mut code = reserve(self.fans.len())?;
        let mut layout = Layout {
            wires: reserve(self.wires)?,
            reads: reserve(self.fans.len())?,
            free: reserve(self.fans.len())?,
        };
        for (i, &fan) in self.fans.iter().enumerate() {
            // Consume all leaves before reserving output space. The last
            // operand of a gate can thus release its location to this gate.
            let action = if i < params {
                Action::Input(i as u32)
            } else {
                match self.gates[i - params] {
                    Inst::Word(w) => Action::Const(w),
                    Inst::Bit(b) => Action::Const(u32::from(b)),
                    Inst::Binary(op, a, b) => Action::Binary(op, layout.read(a)?, layout.read(b)?),
                    Inst::Select(c, y, n) => {
                        Action::Select(layout.read(c)?, layout.read(y)?, layout.read(n)?)
                    }
                    Inst::Call(..) => return Err("unresolved net call".into()),
                }
            };
            if let Some(dst) = layout.publish(fan)? {
                code.push(Write { dst, action });
            }
        }
        let result = layout.read(self.result)? as usize;
        let words = layout.reads.len();
        if layout.free.len() != words || layout.wires.len() != self.wires {
            return Err("incomplete net layout".into());
        }
        Ok(Prepared {
            method: self.method,
            code,
            result,
            words,
        })
    }
}

impl Prepared<'_> {
    /// Required scratch in 32-bit words. This excludes the immutable schedule.
    pub fn words(&self) -> usize {
        self.words
    }

    /// Storage for the schedule's instructions. Excludes its borrowed method.
    pub fn code_bytes(&self) -> usize {
        self.code.capacity() * size_of::<Write>()
    }

    pub fn worker(&self) -> Result<Worker<'_>> {
        let mut frame = reserve(self.words)?;
        frame.resize(self.words, 0);
        Ok(Worker { plan: self, frame })
    }

    /// Evaluate with caller-owned scratch in any initial state. Scratch
    /// contents are private to the caller and may retain intermediate values.
    pub fn reduce_into(&self, args: &[u32], scratch: &mut [u32]) -> Result<u32> {
        self.method.check_args(args)?;
        let frame = scratch
            .get_mut(..self.words)
            .ok_or("net scratch is too short")?;
        Ok(self.execute(args, frame))
    }

    fn execute(&self, args: &[u32], frame: &mut [u32]) -> u32 {
        for write in &self.code {
            // Read operands before storing, including repeated operands.
            let value = match write.action {
                Action::Input(i) => args[i as usize],
                Action::Const(v) => v,
                Action::Binary(op, a, b) => op.eval(frame[a as usize], frame[b as usize]),
                Action::Select(c, y, n) => {
                    frame[if frame[c as usize] == 1 { y } else { n } as usize]
                }
            };
            frame[write.dst as usize] = value;
        }
        frame[self.result]
    }

    /// Evaluate independent rows of a row-major input in order. The caller
    /// supplies the row count even for a nullary method. The byte limit covers
    /// the output, all scratch vectors and optional spacing between them.
    /// Worker stacks, the plan, inputs and allocator overhead require separate
    /// budgets. A single worker runs inline.
    pub fn reduce_batch(
        &self,
        args: &[u32],
        rows: usize,
        workers: usize,
        byte_limit: usize,
    ) -> Result<Vec<u32>> {
        let width = self.method.params.len();
        if rows.checked_mul(width) != Some(args.len()) {
            return Err("net batch input shape mismatch".into());
        }
        if workers == 0 {
            return Err("net batch requires a worker".into());
        }
        if rows == 0 {
            return Ok(Vec::new());
        }
        if width != 0 {
            for input in args.chunks_exact(width) {
                self.method.check_args(input)?;
            }
        }
        let count = if workers == 1 || cfg!(target_family = "wasm") {
            1
        } else {
            workers
                .min(rows)
                .min(std::thread::available_parallelism().map_or(1, usize::from))
        };
        let chunk = rows.div_ceil(count);
        let frames = rows.div_ceil(chunk);
        let packed = frames
            .checked_mul(self.words)
            .ok_or("net scratch size overflow")?;
        let allowance = byte_limit / size_of::<u32>();
        let fits = |a: usize, b: usize| a <= allowance && b <= allowance - a;
        if !fits(rows, packed) {
            return Err("net batch exceeds the output and scratch limit".into());
        }
        // A gap of 15 words keeps distinct workers' writes off the same
        // 64-byte cache line even when the base is aligned to only 4 bytes.
        // Fall back to disjoint packed frames under a tight byte budget.
        let (stride, space) = (frames - 1)
            .checked_mul(15)
            .and_then(|gap| packed.checked_add(gap))
            .filter(|&padded| fits(rows, padded))
            .map_or((self.words, packed), |n| (self.words + 15, n));
        let mut output = reserve(rows)?;
        let mut scratch = reserve(space)?;
        if !fits(output.capacity(), scratch.capacity()) {
            return Err("net allocator capacity exceeds the byte limit".into());
        }
        output.resize(rows, 0);
        scratch.resize(space, 0);
        let run = |start: usize, results: &mut [u32], frame: &mut [u32]| {
            for (i, out) in results.iter_mut().enumerate() {
                let pos = (start + i) * width;
                *out = self.execute(&args[pos..pos + width], frame);
            }
        };
        if chunk == rows {
            run(0, &mut output, &mut scratch);
        } else {
            std::thread::scope(|scope| -> Result<()> {
                for (k, (results, frame)) in output
                    .chunks_mut(chunk)
                    .zip(scratch.chunks_mut(stride))
                    .enumerate()
                {
                    let frame = &mut frame[..self.words];
                    std::thread::Builder::new()
                        .spawn_scoped(scope, move || run(k * chunk, results, frame))
                        .map_err(|e| format!("cannot start reduction worker ({e})"))?;
                }
                Ok(())
            })?;
        }
        Ok(output)
    }
}

impl Worker<'_> {
    /// Reuse this worker's storage. No allocation on the successful path.
    pub fn reduce(&mut self, args: &[u32]) -> Result<u32> {
        self.plan.reduce_into(args, &mut self.frame)
    }
}
