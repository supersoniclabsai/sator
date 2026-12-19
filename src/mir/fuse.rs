//! Symbolic reduction on the same schedule as the reference reducer.
//! Values are immutable definition IDs. A copy is another use of the ID,
//! binary continuations become one instruction and discarded work is pruned.

use super::{comparison, net::Domain, remap, Id, Inst, Op, Ty, MAX_WORK};
use std::collections::HashMap;

pub(super) struct Symbols {
    params: usize,
    optimize: bool,
    body: Vec<Inst>,
    known: HashMap<Inst, Id>,
    // One possible-bit mask per optimized definition. Parameters are
    // unrestricted, including the raw storage of narrower types.
    possible: Vec<u32>,
}

fn associative(op: Op) -> bool {
    matches!(op, Op::Add | Op::Mul | Op::And | Op::Or | Op::Xor)
}

fn commutative(op: Op) -> bool {
    associative(op) || matches!(op, Op::Eq | Op::Ne)
}

// proof/ArithmeticMasks.lean. Fill all bits through the upper bound's
// highest one. Divisibility separately rules out low bits after wrapping.
fn leading(bound: u32) -> u32 {
    u32::MAX.checked_shr(bound.leading_zeros()).unwrap_or(0)
}

fn trailing(n: u32) -> u32 {
    u32::MAX.checked_shl(n).unwrap_or(0)
}

fn sum_mask(a: u32, b: u32) -> u32 {
    if a & b == 0 {
        // No bit position can generate a carry.
        a | b
    } else {
        leading(a.saturating_add(b)) & trailing(a.trailing_zeros().min(b.trailing_zeros()))
    }
}

fn product_mask(a: u32, b: u32) -> u32 {
    // A single possible bit denotes either zero or a power of two.
    if b.is_power_of_two() {
        a << b.trailing_zeros()
    } else if a.is_power_of_two() {
        b << a.trailing_zeros()
    } else {
        leading(a.saturating_mul(b)) & trailing(a.trailing_zeros() + b.trailing_zeros())
    }
}

impl Symbols {
    pub(super) fn new(params: usize, optimize: bool) -> Self {
        Self {
            params,
            optimize,
            body: Vec::new(),
            known: HashMap::new(),
            possible: Vec::new(),
        }
    }

    fn emit(&mut self, inst: Inst) -> Id {
        let id = self.params + self.body.len();
        if self.optimize {
            // Inst equality includes the literal variant. Word(1) and
            // Bit(true) never coincide. Operand IDs determine their types.
            if let Some(&old) = self.known.get(&inst) {
                return old;
            }
            self.possible.push(self.infer(&inst));
            self.known.insert(inst.clone(), id);
        }
        self.body.push(inst);
        id
    }

    fn producer(&self, id: Id) -> Option<&Inst> {
        self.body.get(id.checked_sub(self.params)?)
    }

    fn constant(&self, id: Id) -> Option<u32> {
        match self.producer(id)? {
            Inst::Word(x) => Some(*x),
            Inst::Bit(b) => Some(u32::from(*b)),
            _ => None,
        }
    }

    fn mask(&self, id: Id) -> u32 {
        if id < self.params {
            u32::MAX
        } else {
            self.possible[id - self.params]
        }
    }

    // Literal bits survive OR. Look through just one definition when a
    // comparison needs the lower bound. Unrestricted parameters start at 0.
    fn required(&self, id: Id, literal: Option<u32>) -> u32 {
        if let Some(c) = literal {
            return c;
        }
        match self.producer(id) {
            Some(&Inst::Binary(Op::Or, _, bits)) => self.constant(bits).unwrap_or(0),
            _ => 0,
        }
    }

    // proof/ArithmeticRewrite.lean. The endpoints are inclusive, so equality
    // at an endpoint can resolve <= without establishing the corresponding <.
    fn compare(&self, op: Op, x: Id, y: Id, left: Option<u32>, right: Option<u32>) -> Option<bool> {
        let (lo_x, hi_x) = (self.required(x, left), self.mask(x));
        let (lo_y, hi_y) = (self.required(y, right), self.mask(y));
        // The checked SATOR pass decides strict order. Reverse operands
        // for greater-than and complement known answers for weak order.
        let answer = match op {
            Op::Lt | Op::Ge => comparison::decide_lt(lo_x, hi_x, lo_y, hi_y),
            Op::Gt | Op::Le => comparison::decide_lt(lo_y, hi_y, lo_x, hi_x),
            Op::Eq | Op::Ne => {
                return comparison::disjoint(lo_x, hi_x, lo_y, hi_y).then_some(op == Op::Ne);
            }
            _ => return None,
        };
        match answer {
            0 => Some(matches!(op, Op::Ge | Op::Le)),
            1 => Some(matches!(op, Op::Lt | Op::Gt)),
            _ => None,
        }
    }

    // See proof/Inference.lean and proof/ArithmeticMasks.lean.
    fn infer(&self, inst: &Inst) -> u32 {
        match *inst {
            Inst::Word(value) => value,
            Inst::Bit(b) => u32::from(b),
            Inst::Binary(Op::And, a, b) => self.mask(a) & self.mask(b),
            Inst::Binary(Op::Or | Op::Xor, a, b) | Inst::Select(_, a, b) => {
                self.mask(a) | self.mask(b)
            }
            Inst::Binary(Op::Add, a, b) => sum_mask(self.mask(a), self.mask(b)),
            Inst::Binary(Op::Sub, a, b) => {
                // Underflow can set every high bit.
                trailing(
                    self.mask(a)
                        .trailing_zeros()
                        .min(self.mask(b).trailing_zeros()),
                )
            }
            Inst::Binary(Op::Mul, a, b) => product_mask(self.mask(a), self.mask(b)),
            Inst::Call(..) => u32::MAX,
            Inst::Binary(..) => 1,
        }
    }

    // One-bit extraction often observes a merge of selected bits from
    // a logical shift. Follow only one edge per step and keep all shared
    // producers intact. One word of steps bounds work on long chains.
    fn observed(&self, mut id: Id, keep: u32) -> Id {
        for _ in 0..u32::BITS {
            let Some(&Inst::Binary(Op::Or | Op::Xor, a, b)) = self.producer(id) else {
                break;
            };
            if self.mask(a) & keep == 0 {
                id = b;
            } else if self.mask(b) & keep == 0 {
                id = a;
            } else {
                break;
            }
        }
        id
    }

    pub(super) fn finish(mut self, result: Id) -> Result<(Vec<Inst>, Id), String> {
        if !self.optimize {
            return Ok((self.body, result));
        }

        // A chain rewrite can emit one extra literal per input gate. Remove
        // superseded producers only after every consumer has been considered.
        let total = self.params + self.body.len();
        let mut live = vec![false; total];
        live[result] = true;
        for (i, inst) in self.body.iter().enumerate().rev() {
            if live[self.params + i] {
                remap(inst, |id| {
                    live[id] = true;
                    Ok(id)
                })?;
            }
        }
        let mut ids: Vec<Id> = (0..total).collect();
        let mut dst = 0;
        for src in 0..self.body.len() {
            if live[self.params + src] {
                let id = self.params + dst;
                if id >= MAX_WORK {
                    return Err("fused scalar net exceeded its value budget".into());
                }
                ids[self.params + src] = id;
                self.body[dst] = remap(&self.body[src], |old| Ok(ids[old]))?;
                dst += 1;
            }
        }
        self.body.truncate(dst);
        Ok((self.body, ids[result]))
    }
}

impl Domain for Symbols {
    type Value = Id;

    fn input(&self, i: Id) -> Id {
        i
    }

    fn literal(&mut self, ty: Ty, word: u32) -> Id {
        self.emit(match ty {
            Ty::U32 => Inst::Word(word),
            Ty::Bool => Inst::Bit(word == 1),
        })
    }

    fn binary(&mut self, ty: Ty, op: Op, mut x: Id, mut y: Id) -> Id {
        if !self.optimize {
            return self.emit(Inst::Binary(op, x, y));
        }
        let (left, right) = (self.constant(x), self.constant(y));
        if let (Some(a), Some(b)) = (left, right) {
            return self.literal(ty, op.eval(a, b));
        }
        if x == y {
            match op {
                Op::And | Op::Or => return x,
                Op::Sub | Op::Xor | Op::Ne | Op::Lt | Op::Gt => return self.literal(ty, 0),
                Op::Eq | Op::Le | Op::Ge => return self.literal(ty, 1),
                Op::Add | Op::Mul => {}
            }
        }
        if matches!(op, Op::Eq | Op::Ne | Op::Lt | Op::Gt | Op::Le | Op::Ge) {
            if let Some(value) = self.compare(op, x, y, left, right) {
                return self.emit(Inst::Bit(value));
            }
        }
        if commutative(op) && (left.is_some() || (right.is_none() && x > y)) {
            std::mem::swap(&mut x, &mut y);
        }

        if op == Op::And && self.mask(x) & self.mask(y) == 0 {
            return self.literal(ty, 0);
        }
        if let Some(mut b) = self.constant(y) {
            match op {
                Op::And => {
                    x = self.observed(x, b);
                    if self.mask(x) & b == self.mask(x) {
                        return x;
                    }
                }
                Op::Or if self.mask(x) & b == self.mask(x) => return y,
                _ => {}
            }
            if associative(op) {
                // (base op a) op b becomes base op (a op b). No mutation
                // of the inner definition, which may have other users.
                if let Some(&Inst::Binary(inner, base, literal)) = self.producer(x) {
                    if inner == op {
                        if let Some(a) = self.constant(literal) {
                            b = op.eval(a, b);
                            x = base;
                            y = self.literal(ty, b);
                        }
                    }
                }
            }
            match (op, b) {
                (Op::Mul | Op::And, 0) => return y,
                (Op::Add | Op::Sub | Op::Or | Op::Xor, 0) | (Op::Mul, 1) => return x,
                _ => {}
            }
        }
        self.emit(Inst::Binary(op, x, y))
    }

    fn select(&mut self, c: Id, y: Id, n: Id) -> Id {
        if self.optimize {
            if y == n {
                return y;
            }
            if let Some(guard) = self.constant(c) {
                return if guard == 1 { y } else { n };
            }
        }
        self.emit(Inst::Select(c, y, n))
    }
}
