//! Prepare four independent loop inputs side by side in a map or sum worker.
//! Commit the checked suffixes in index order. See Dispatch.ordered_result.
use super::{
    lanes::{Budget, Mode},
    Emitter, Expr, Function, Node, Stmt, Ty,
};
use std::fmt::Write;
use std::ops::Range;

const SOURCE_LIMIT: usize = 16 * 1024 * 1024;
const EXTRA_LIMIT: usize = 1024 * 1024;

fn scalar(t: &Ty) -> bool {
    matches!(t, Ty::U32 | Ty::U64 | Ty::Bool | Ty::F32 | Ty::F64)
}

// The only writes that can survive an outer iteration are to these
// accumulators. Neither initialization nor the inner step may read them.
fn depends(e: &Expr, accumulators: &[Stmt]) -> bool {
    match &e.kind {
        Node::Var(x) => accumulators
            .iter()
            .any(|s| matches!(s, Stmt::Let(v,_) if v == x)),
        Node::Unary(_, a) | Node::Field(a, _) => depends(a, accumulators),
        Node::Binary(_, a, b) => depends(a, accumulators) || depends(b, accumulators),
        Node::Builtin(_, args) | Node::Call(_, args) => {
            args.iter().any(|arg| depends(arg, accumulators))
        }
        Node::Index(..) | Node::Parallel { .. } => true,
        Node::Word(_)
        | Node::WideWord(_)
        | Node::BigNat(_)
        | Node::Bool(_)
        | Node::Float(_)
        | Node::Double(_) => false,
    }
}

fn ordered(stmts: &[Stmt], accumulators: &[Stmt], budget: &mut Budget<'_>) -> bool {
    stmts.iter().all(|s| match s {
        Stmt::Let(_, e) => scalar(&e.ty) && budget.expr(e, 0),
        Stmt::Assign(
            Expr {
                kind: Node::Var(key),
                ..
            },
            e,
        ) => {
            accumulators
                .iter()
                .any(|a| matches!(a, Stmt::Let(v, _) if v == key))
                && budget.expr(e, 0)
        }
        Stmt::If(c, a, b) => {
            budget.expr(c, 0)
                && ordered(a, accumulators, budget)
                && ordered(b, accumulators, budget)
        }
        _ => false,
    })
}

impl Emitter<'_> {
    fn ordered_loop(&self, f: &Function) -> Option<String> {
        let [outer @ .., Stmt::For(i, lo, hi, body), ret @ Stmt::Return(Some(value))] =
            f.body.as_slice()
        else {
            return None;
        };
        if outer.len() > 16
            || f.params.len() > 16
            || !f.params.iter().all(|(_, ty)| scalar(ty))
            || !outer
                .iter()
                .all(|s| matches!(s, Stmt::Let(_,e) if scalar(&e.ty)))
        {
            return None;
        }
        let at = body.iter().position(|s| matches!(s, Stmt::For(..)))?;
        let (prep, rest) = body.split_at(at);
        let [Stmt::For(j, a, b, steps), suffix @ ..] = rest else {
            return None;
        };
        let common = |e: &Expr| match &e.kind {
            Node::Word(_) => true,
            Node::Var(v) => f.params.iter().any(|(name, _)| name == v),
            _ => false,
        };
        if prep.is_empty()
            || suffix.is_empty()
            || !common(a)
            || !common(b)
            || prep.len() + steps.len() > 32
        {
            return None;
        }

        let mut budget = Budget::new(self.module, 1024);
        let mut fields = String::from("(");
        let mut bind = String::from("(");
        for s in prep {
            let Stmt::Let(name, e) = s else {
                return None;
            };
            if !scalar(&e.ty) || !budget.expr(e, 0) || depends(e, outer) {
                return None;
            }
            let _ = write!(fields, "v_{name},");
            let _ = write!(bind, "mut v_{name},");
        }
        fields.push(')');
        bind.push(')');
        let before = budget.left();
        let mut changed = false;
        let mut updates_float = false;
        for s in steps {
            let value = match s {
                Stmt::Let(_, e) => e,
                Stmt::Assign(
                    Expr {
                        kind: Node::Var(key),
                        ..
                    },
                    value,
                ) if prep.iter().any(|s| matches!(s, Stmt::Let(v,_) if v == key)) => {
                    changed = true;
                    updates_float |= value.ty == Ty::F32;
                    value
                }
                _ => return None,
            };
            if !scalar(&value.ty) || !budget.expr(value, 0) || depends(value, outer) {
                return None;
            }
        }
        // Suffix evaluations are never speculated. Their checked arithmetic
        // runs at the original logical index with the exact preceding state.
        budget.checked = true;
        // Private floating-point recurrence steps can be latency bound
        // even when the inner expression has relatively few nodes.
        let minimum = if updates_float { 8 } else { 12 };
        if !changed
            || before - budget.left() < minimum
            || !ordered(suffix, outer, &mut budget)
            || !ordered(outer, &[], &mut budget)
            || !budget.expr(lo, 0)
            || !budget.expr(hi, 0)
            || !budget.expr(value, 0)
        {
            return None;
        }
        let render = |stmts: &[Stmt]| {
            let mut s = String::new();
            self.block(&mut s, stmts, None).ok()?;
            Some(s)
        };
        let init = render(prep)?;
        let step = render(steps)?;
        let finish = render(suffix)?;
        let mut out = render(outer)?;
        let _ = writeln!(
            out,
            "let st_lo = {}; let st_hi = {};",
            self.expr(lo),
            self.expr(hi)
        );
        out.push_str("let st_groups = st_hi.saturating_sub(st_lo) / 4;\n");
        out.push_str("for st_g in 0..st_groups {\nlet st_base = st_lo + st_g * 4;\n");
        for lane in 0..4 {
            let _ = writeln!(
                out,
                "let mut st_s{lane} = {{ let v_{i} = st_base + {lane};\n{init}{fields} }};"
            );
        }
        let _ = writeln!(
            out,
            "for v_{j} in ({})..({}) {{",
            self.expr(a),
            self.expr(b)
        );
        for lane in 0..4 {
            let _ = writeln!(out, "st_s{lane} = {{ let v_{i} = st_base + {lane}; let {bind} = st_s{lane};\n{step}{fields} }};");
        }
        out.push_str("}\n");
        for lane in 0..4 {
            let _ = writeln!(
                out,
                "{{ let v_{i} = st_base + {lane}; let {bind} = st_s{lane};\n{finish}}}"
            );
        }
        let _ = writeln!(out, "}}\nfor v_{i} in st_lo + st_groups * 4..st_hi {{");
        self.block(&mut out, body, None).ok()?;
        out.push_str("}\n");
        self.block(&mut out, std::slice::from_ref(ret), None).ok()?;
        Some(out)
    }

    // Dispatch classification is complete after emitting all methods.
    // Keep the same scalar signature for ordinary callers of a worker.
    pub(super) fn order_workers(&self, source: String, bodies: Vec<Range<usize>>) -> String {
        let mut extra = SOURCE_LIMIT.saturating_sub(source.len()).min(EXTRA_LIMIT);
        let mut result = String::new();
        let mut last = 0;
        for (id, body) in bodies.into_iter().enumerate() {
            if extra == 0 {
                break;
            }
            if !matches!(self.modes[id].get(), Some(Mode::Scalar)) || body.len() > 16384 {
                continue;
            }
            let Some(code) = self.ordered_loop(&self.module.functions[id]) else {
                continue;
            };
            let charge = code.len().saturating_sub(body.len());
            if charge > extra {
                continue;
            }
            result.push_str(&source[last..body.start]);
            result.push_str(&code);
            last = body.end;
            extra -= charge;
        }
        if last == 0 {
            return source;
        }
        result.push_str(&source[last..]);
        result
    }
}
