//! Schedule independent private increments. See proof/PrivateUpdates.lean.
use super::{Emitter, Expr, Node, Result, Stmt, Ty};

#[derive(PartialEq)]
struct Slot<'a> {
    array: &'a str,
    key: &'a str,
    offset: u32,
}

fn slot(expr: &Expr) -> Option<Slot<'_>> {
    if expr.ty != Ty::U32 {
        return None;
    }
    let Node::Index(a, index) = &expr.kind else {
        return None;
    };
    let Node::Var(array) = &a.kind else {
        return None;
    };
    let (key, offset) = match &index.kind {
        Node::Var(key) => (key, 0),
        Node::Binary(op, x, y) if op == "+" => match (&x.kind, &y.kind) {
            (Node::Var(key), Node::Word(d)) if *d <= 65535 => (key, *d),
            _ => return None,
        },
        _ => return None,
    };
    Some(Slot { array, key, offset })
}

fn increment(stmt: &Stmt) -> Option<(Slot<'_>, &Expr)> {
    let Stmt::Assign(lhs, rhs) = stmt else {
        return None;
    };
    let Node::Binary(op, load, add) = &rhs.kind else {
        return None;
    };
    let dst = slot(lhs)?;
    if op != "+"
        || add.ty != Ty::U32
        || !matches!(add.kind, Node::Var(_) | Node::Word(_))
        || slot(load)? != dst
    {
        return None;
    }
    Some((dst, add))
}

impl Emitter<'_> {
    pub(super) fn private_updates(&mut self, stmts: &[Stmt]) -> Result<usize> {
        if !self.local_only() || stmts.len() < 2 {
            return Ok(0);
        }
        let Some((first, value)) = increment(&stmts[0]) else {
            return Ok(0);
        };
        if first.offset != 0 {
            return Ok(0);
        }
        let mut group = vec![(0, value)];
        let mut largest = 0;
        for stmt in stmts.iter().skip(1).take(3) {
            let Some((slot, value)) = increment(stmt) else {
                break;
            };
            if slot.array != first.array
                || slot.key != first.key
                || group.iter().any(|(d, _)| *d == slot.offset)
            {
                break;
            }
            largest = largest.max(slot.offset);
            group.push((slot.offset, value));
        }
        if group.len() == 1 {
            return Ok(0);
        }
        let view = self.lookup(first.array)?.slice()?;
        if !view.private || view.columns.is_some() || view.step != "1" {
            return Ok(0);
        }
        self.compaction
            .record(view.packing, super::compact::Width::Word)?;
        // Check the key first so that adding the largest displacement
        // cannot wrap. A failing lane exposes none of its private writes.
        let k = self.lookup(first.key)?.scalar()?;
        let bad = self.pred("ge.u32", format_args!("{k}, {}", view.len))?;
        self.line(format_args!("@{bad} bra INVALID_INDEX;"))?;
        let last = self.word("add.u32", format_args!("{k}, {largest}"))?;
        let bad = self.pred("ge.u32", format_args!("{last}, {}", view.len))?;
        self.line(format_args!("@{bad} bra INVALID_INDEX;"))?;

        let base = self.address(&view.ptr, &k, "1")?;
        let mut pending = Vec::with_capacity(group.len());
        for (d, value) in &group {
            let bytes = d * 4;
            let old = self.word("ld.local.u32", format_args!("[{base}+{bytes}]"))?;
            pending.push((bytes, old, value));
        }
        for (bytes, old, delta) in pending {
            let value = self.expr(delta)?.scalar()?;
            let new = self.word("add.u32", format_args!("{old}, {value}"))?;
            self.line(format_args!("st.local.u32 [{base}+{bytes}], {new};"))?;
        }
        Ok(group.len())
    }
}
