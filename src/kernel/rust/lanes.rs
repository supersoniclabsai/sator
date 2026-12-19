//! Classify CPU dispatches and expose independent, total recurrences
//! to the host vectorizer. See Threading.lockstep and Threading.lanes.
use super::{ty, Emitter, Expr, Function, Module, Node, Result, Stmt, Ty};
use std::collections::BTreeSet;
use std::fmt::Write;

pub(super) enum Mode {
    Scalar,
    Cheap,
    Packed {
        loop_at: usize,
        helpers: BTreeSet<usize>,
    },
}

// Bound the expanded cost of every transitive call occurrence. This also
// rejects cycles and prevents deep or branching call graphs from expanding.
pub(super) struct Budget<'a> {
    module: &'a Module,
    remaining: usize,
    helpers: BTreeSet<usize>,
    // Non-speculative code may retain a checked operation in its original
    // position. Lane preparation and whole-worker packing require totality.
    pub(super) checked: bool,
}

fn values(f: &Function) -> bool {
    // Packed workers and their inline helpers copy the body without its
    // entry checks. A computed dimension can fail even in a straight line.
    !f.signature.computed()
        && !matches!(f.ret, Ty::Array(_) | Ty::Unit)
        && f.params.iter().all(|(_, t)| {
            matches!(
                t,
                Ty::U32 | Ty::U64 | Ty::I32 | Ty::I64 | Ty::F32 | Ty::F64 | Ty::Bool
            )
        })
}

impl<'a> Budget<'a> {
    pub(super) fn new(module: &'a Module, remaining: usize) -> Self {
        Self {
            module,
            remaining,
            helpers: BTreeSet::new(),
            checked: false,
        }
    }

    pub(super) fn left(&self) -> usize {
        self.remaining
    }

    pub(super) fn expr(&mut self, e: &Expr, depth: usize) -> bool {
        if self.remaining == 0 || depth >= 64 || e.ty.contains(&Ty::Nat) {
            return false;
        }
        self.remaining -= 1;
        let d = depth + 1;
        match &e.kind {
            Node::Word(_)
            | Node::WideWord(_)
            | Node::BigNat(_)
            | Node::Bool(_)
            | Node::Float(_)
            | Node::Double(_)
            | Node::Var(_) => true,
            Node::Unary(_, a) | Node::Field(a, _) => self.expr(a, d),
            Node::Binary(op, a, b) => {
                (self.checked
                    || !(matches!(a.ty, Ty::U32 | Ty::U64 | Ty::I32 | Ty::I64 | Ty::Nat)
                        && matches!(op.as_str(), "/" | "%")))
                    && self.expr(a, d)
                    && self.expr(b, d)
            }
            Node::Index(..) | Node::Parallel { .. } => false,
            Node::Builtin(name, args) => name != "buffer" && args.iter().all(|a| self.expr(a, d)),
            Node::Call(id, args) => {
                let f = &self.module.functions[*id];
                if !values(f) || !args.iter().all(|a| self.expr(a, d)) {
                    return false;
                }
                self.helpers.insert(*id);
                f.body.iter().all(|s| self.straight(s, d))
            }
        }
    }

    fn straight(&mut self, stmt: &Stmt, depth: usize) -> bool {
        match stmt {
            Stmt::Let(_, e) | Stmt::Return(Some(e)) => self.expr(e, depth),
            Stmt::Assign(place, e) if matches!(place.kind, Node::Var(_)) => self.expr(e, depth),
            _ => false,
        }
    }
}

pub(super) fn classify(module: &Module, worker: usize) -> Mode {
    let f = &module.functions[worker];
    if !values(f) {
        return Mode::Scalar;
    }
    let mut budget = Budget::new(module, 2048);
    let mut loop_at = None;
    for (at, stmt) in f.body.iter().enumerate() {
        if let Stmt::For(_, lo, hi, inner) = stmt {
            // Only constants and unmodified shared scalar captures can
            // determine a common iteration interval for all four lanes.
            let shared = |e: &Expr| match &e.kind {
                Node::Word(_) => true,
                Node::Var(v) => {
                    f.params.iter().skip(1).any(|(p, _)| p == v)
                        && !f.body[..at].iter().any(|s| {
                            matches!(s,
                        Stmt::Assign(Expr { kind: Node::Var(x), .. }, _) if x == v)
                        })
                }
                _ => false,
            };
            if loop_at.is_some()
                || !shared(lo)
                || !shared(hi)
                || !inner
                    .iter()
                    .all(|s| !matches!(s, Stmt::Return(_)) && budget.straight(s, 0))
            {
                return Mode::Scalar;
            }
            loop_at = Some(at);
        } else if !budget.straight(stmt, 0) {
            return Mode::Scalar;
        }
    }
    match loop_at {
        Some(index) if budget.remaining <= 2048 - 64 => Mode::Packed {
            loop_at: index,
            helpers: budget.helpers,
        },
        None if budget.remaining >= 2048 - 128 => Mode::Cheap,
        _ => Mode::Scalar,
    }
}

impl Emitter<'_> {
    fn lanes(&self, out: &mut String, body: &[Stmt]) -> Result<()> {
        for s in body {
            for lane in 0..4 {
                let e = Self {
                    lane: Some(lane),
                    packed: true,
                    ..*self
                };
                e.block(out, std::slice::from_ref(s), None)?;
            }
        }
        Ok(())
    }

    // Clone only helpers called by packed workers. Avoid forced inlining
    // in unrelated functions or the original scalar tail.
    pub(super) fn emit_packed(&self, out: &mut String) -> Result<()> {
        let mut inline = BTreeSet::new();
        for (id, job) in self.modes.iter().enumerate() {
            let Some(Mode::Packed { loop_at, helpers }) = job.get() else {
                continue;
            };
            inline.extend(helpers.iter().copied());
            let f = &self.module.functions[id];
            let params = f
                .params
                .iter()
                .map(|(name, t)| format!("v_{name}:{}", ty(t)))
                .collect::<Vec<_>>()
                .join(",");
            let _ = writeln!(out, "fn st_lanes{id}({params}) -> [{};4] {{", ty(&f.ret));
            for (index, (v, _)) in f.params.iter().enumerate() {
                for lane in 0..4 {
                    let offset = if index == 0 { lane } else { 0 };
                    if offset == 0 {
                        let _ = writeln!(out, "let mut w{lane}_{v} = v_{v};");
                    } else {
                        let _ = writeln!(out, "let mut w{lane}_{v} = v_{v} + {offset}u32;");
                    }
                }
            }
            let Some((Stmt::Return(Some(ret)), body)) = f.body.split_last() else {
                return Err("invalid packed worker return".into());
            };
            self.lanes(out, &body[..*loop_at])?;
            let Stmt::For(counter, lo, hi, inner) = &body[*loop_at] else {
                return Err("invalid packed worker loop".into());
            };
            let _ = writeln!(out, "for it in ({})..({}) {{", self.expr(lo), self.expr(hi));
            for lane in 0..4 {
                let _ = writeln!(out, "let w{lane}_{counter} = it;");
            }
            self.lanes(out, inner)?;
            out.push_str("}\n");
            self.lanes(out, &body[loop_at + 1..])?;
            out.push('[');
            for lane in 0..4 {
                let e = Self {
                    lane: Some(lane),
                    packed: true,
                    ..*self
                };
                let _ = write!(out, "{},", e.expr(ret));
            }
            out.push_str("]\n}\n");
        }
        let packed = Self {
            packed: true,
            ..*self
        };
        for id in inline {
            let f = &self.module.functions[id];
            let params = f
                .params
                .iter()
                .map(|(v, t)| format!("mut v_{v}:{}", ty(t)))
                .collect::<Vec<_>>()
                .join(",");
            let _ = writeln!(
                out,
                "#[inline(always)]\nfn st_helper{id}({params}) -> {} {{",
                ty(&f.ret)
            );
            packed.block(out, &f.body, None)?;
            out.push_str("}\n");
        }
        Ok(())
    }
}
