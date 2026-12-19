//! Lower a balanced, read-only U32 or U64 range sum into the existing CPU/GPU
//! reduction. Matching the entire recurrence is important: a changed
//! capture, split point or base condition changes the set of leaves.
//! See proof/RecursiveSum.lean and proof/KernelWideSum.lean.
mod tree;

use super::{Expr, Function, Module, Node, Stmt, Ty};

fn var(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, Node::Var(s) if s == name)
}
fn pair<'a>(e: &'a Expr, op: &str) -> Option<(&'a Expr, &'a Expr)> {
    match &e.kind {
        Node::Binary(symbol, a, b) if symbol == op => Some((a, b)),
        _ => None,
    }
}
fn leaf(e: &Expr) -> bool {
    match &e.kind {
        Node::Parallel { .. } | Node::Call(..) => false,
        Node::Builtin(op, args) => op != "buffer" && args.iter().all(leaf),
        Node::Binary(_, x, y) | Node::Index(x, y) => leaf(x) && leaf(y),
        Node::Unary(_, x) | Node::Field(x, _) => leaf(x),
        _ => true,
    }
}
/// A direct pair of calls can run independently when argument evaluation
/// is read-only and the method cannot borrow caller-owned mutable storage.
/// Boolean short-circuiting must never enter this path.
pub(super) fn siblings<'a>(e: &'a Expr, id: usize, f: &Function) -> Option<(&'a Expr, &'a Expr)> {
    let (l, r) = match &e.kind {
        Node::Binary(op, a, b) if !matches!(op.as_str(), "&&" | "||") => (a.as_ref(), b.as_ref()),
        Node::Builtin(op, args) if matches!(op.as_str(), "min" | "max") => (&args[0], &args[1]),
        _ => return None,
    };
    let child = |x: &Expr| matches!(&x.kind, Node::Call(c,args) if *c==id && args.iter().all(leaf));
    if child(l) && child(r) && f.params.iter().all(|(_, t)| !matches!(t, Ty::Mut(_))) {
        Some((l, r))
    } else {
        None
    }
}

fn matches_sum(f: &Function, id: usize) -> Option<()> {
    // The range reduction skips method entries at internal nodes.
    if f.signature.computed() {
        return None;
    }
    let [(lo, Ty::U32), (hi, Ty::U32), captures @ ..] = f.params.as_slice() else {
        return None;
    };
    if !matches!(f.ret, Ty::U32 | Ty::U64) || captures.iter().any(|(_, t)| matches!(t, Ty::Mut(_)))
    {
        return None;
    }
    let [Stmt::If(guard, yes, no), Stmt::Let(mid, split), Stmt::Return(Some(join))] =
        f.body.as_slice()
    else {
        return None;
    };
    let [Stmt::Return(Some(value))] = yes.as_slice() else {
        return None;
    };
    if !no.is_empty() || !leaf(value) {
        return None;
    }
    let span = |e: &Expr| pair(e, "-").is_some_and(|(x, y)| var(x, hi) && var(y, lo));
    let (len, one) = pair(guard, "<=")?;
    let (base, half) = pair(split, "+")?;
    let (len2, two) = pair(half, "/")?;
    if !span(len)
        || !matches!(one.kind, Node::Word(1))
        || !var(base, lo)
        || !span(len2)
        || !matches!(two.kind, Node::Word(2))
    {
        return None;
    }
    let call = |e: &Expr, start: &str, end: &str| {
        let Node::Call(callee, args) = &e.kind else {
            return false;
        };
        *callee == id
            && var(&args[0], start)
            && var(&args[1], end)
            && args[2..]
                .iter()
                .zip(captures)
                .all(|(a, (key, _))| var(a, key))
    };
    let (l, r) = pair(join, "+")?;
    (call(l, lo, mid) && call(r, mid, hi)).then_some(())
}

fn word(kind: Node) -> Expr {
    Expr {
        ty: Ty::U32,
        kind,
        contextual: false,
    }
}
fn read(key: &str) -> Expr {
    word(Node::Var(key.into()))
}
fn binary(op: &str, a: Expr, b: Expr) -> Expr {
    word(Node::Binary(op.into(), Box::new(a), Box::new(b)))
}

pub(super) fn lower(module: &mut Module) {
    let original = module.functions.len();
    for id in 0..original {
        let worker = module.functions.len();
        let f = &mut module.functions[id];
        if matches_sum(f, id).is_none() {
            continue;
        }
        let lo = f.params[0].0.clone();
        let hi = f.params[1].0.clone();
        // Source identifiers have a 128-byte limit. Generate distinct,
        // legal Rust bindings without reserving any Sator identifiers.
        let fresh = |stem: &str| {
            (0..)
                .map(|i| format!("st_{stem}_{i}"))
                .find(|key| !f.params.iter().any(|(k, _)| k == key))
                .unwrap()
        };
        let lane = fresh("lane");
        let base = fresh("base");
        let mut params = f.params.clone();
        params[0].0 = lane.clone();
        params[1].0 = base.clone();
        let mut args = vec![read(&lo)];
        args.extend(f.params[2..].iter().map(|(k, t)| Expr {
            contextual: false,
            ty: t.clone(),
            kind: Node::Var(k.clone()),
        }));
        let Stmt::If(_, yes, _) = &f.body[0] else {
            unreachable!()
        };
        let body = vec![
            Stmt::Let(lo.clone(), binary("+", read(&base), read(&lane))),
            Stmt::Let(hi.clone(), binary("+", read(&lo), word(Node::Word(1)))),
            yes[0].clone(),
        ];
        // Preserve the original empty-range result, which need not be 0.
        f.body.truncate(1);
        let ret = f.ret.clone();
        f.body.push(Stmt::Return(Some(Expr {
            contextual: false,
            ty: ret.clone(),
            kind: Node::Parallel {
                sum: true,
                worker,
                args,
                count: Box::new(binary("-", read(&hi), read(&lo))),
            },
        })));
        let name = format!("range_leaf_{id}");
        module.functions.push(Function {
            signature: Default::default(),
            name,
            params,
            ret,
            body,
        });
    }
}

#[cfg(test)]
mod tests;
