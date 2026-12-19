//! A single sufficient guard for a flat host loop. See proof/HostRanges.lean.
//! This never changes iteration order, including reads of earlier writes.
use super::{array, Expr, Node, Stmt, Ty};

#[derive(Default)]
pub(super) struct Range<'a> {
    pub vector: &'a str,
    pub stride: u32,
    pub offset: u32,
    accesses: usize,
}

struct Counter<'a> {
    name: &'a str,
    reverse: Option<&'a str>,
}

impl Counter<'_> {
    fn matches(&self, e: &Expr) -> bool {
        matches!(&e.kind, Node::Var(x) if x == self.name || Some(x.as_str()) == self.reverse)
    }

    // Exactly one multiplication followed by one addition, either optional.
    // No additional operation may be hidden in an index.
    fn affine(&self, e: &Expr) -> Option<(u32, u32)> {
        fn literal_side<'a>(e: &'a Expr, want: &str) -> Option<(&'a Expr, u32)> {
            match &e.kind {
                Node::Binary(op, a, b) if op == want => match (&a.kind, &b.kind) {
                    (Node::Word(k), _) => Some((b, *k)),
                    (_, Node::Word(k)) => Some((a, *k)),
                    _ => None,
                },
                _ => None,
            }
        }
        let (scaled, offset) = literal_side(e, "+").unwrap_or((e, 0));
        let (base, stride) = literal_side(scaled, "*").unwrap_or((scaled, 1));
        self.matches(base).then_some((stride, offset))
    }
}

impl<'a> Range<'a> {
    fn visit(&mut self, e: &'a Expr, counter: &Counter<'_>) -> Option<()> {
        if !matches!(e.ty, Ty::U32 | Ty::Bool) {
            return None;
        }
        match &e.kind {
            Node::Index(base, index) if array(&base.ty) == Some(&Ty::U32) => {
                let Node::Var(key) = &base.kind else {
                    return None;
                };
                if self.accesses != 0 && self.vector != key {
                    return None;
                }
                let (stride, offset) = counter.affine(index)?;
                self.vector = key;
                self.stride = self.stride.max(stride);
                self.offset = self.offset.max(offset);
                self.accesses += 1;
            }
            Node::Word(_) | Node::Bool(_) | Node::Var(_) => {}
            Node::Unary(_, a) => self.visit(a, counter)?,
            Node::Binary(_, a, b) => {
                self.visit(a, counter)?;
                self.visit(b, counter)?;
            }
            Node::Call(_, args) | Node::Builtin(_, args) => {
                // Scalar-only arguments cannot rebind or mutate the vector.
                for a in args {
                    self.visit(a, counter)?;
                }
            }
            _ => return None,
        }
        Some(())
    }
}

fn same_limit(a: &Expr, b: &Expr) -> bool {
    match (&a.kind, &b.kind) {
        (Node::Word(x), Node::Word(y)) => x == y,
        (Node::Var(x), Node::Var(y)) => x == y,
        _ => false,
    }
}

pub(super) fn analyze<'a>(key: &str, lo: &Expr, hi: &Expr, body: &'a [Stmt]) -> Option<Range<'a>> {
    if !matches!(lo.kind, Node::Word(0)) || !matches!(hi.kind, Node::Word(_) | Node::Var(_)) {
        return None;
    }
    let mut counter = Counter {
        name: key,
        reverse: None,
    };
    let mut range = Range::default();
    for stmt in body {
        match stmt {
            Stmt::Let(name, value) => {
                range.visit(value, &counter)?;
                if let Node::Binary(op, top, i) = &value.kind {
                    if op == "-"
                        && same_limit(top, hi)
                        && matches!(&i.kind, Node::Var(k) if k == key)
                    {
                        counter.reverse = Some(name);
                    }
                }
            }
            Stmt::Assign(lhs, rhs) if matches!(lhs.kind, Node::Index(..)) => {
                range.visit(rhs, &counter)?;
                range.visit(lhs, &counter)?;
            }
            // No scalar assignment, nested scope, alias or storage transfer.
            _ => return None,
        }
    }
    (range.accesses >= 2).then_some(range)
}
