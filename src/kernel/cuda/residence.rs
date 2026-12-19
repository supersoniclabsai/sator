//! Retain only map results whose reads are immutable worker captures.
//! A host use disables retention across every connected swap, including
//! swaps in rarely executed branches. See proof/DeviceFlow.lean.
use super::{array, Expr, Function, Node, Stmt, Ty};
use std::collections::{HashMap, HashSet};

#[derive(Default)]
struct Uses<'a> {
    packed: bool,
    declared: HashSet<&'a str>,
    candidates: HashMap<&'a str, &'static str>,
    inputs: HashSet<&'a str>,
    host: HashSet<&'a str>,
    swaps: HashMap<&'a str, Vec<&'a str>>,
}

impl<'a> Uses<'a> {
    fn declare(&mut self, name: &'a str) {
        if !self.declared.insert(name) {
            self.host.insert(name);
        }
    }

    fn expr(&mut self, e: &'a Expr) {
        match &e.kind {
            Node::Var(name) => {
                self.host.insert(name);
            }
            Node::Field(a, _) | Node::Unary(_, a) => self.expr(a),
            Node::Binary(_, a, b) | Node::Index(a, b) => {
                self.expr(a);
                self.expr(b);
            }
            Node::Builtin(_, args) | Node::Call(_, args) => {
                for a in args {
                    self.expr(a);
                }
            }
            Node::Parallel { count, args, .. } => {
                self.expr(count);
                for a in args {
                    if let Node::Var(name) = &a.kind {
                        self.inputs.insert(name);
                    } else {
                        self.expr(a);
                    }
                }
            }
            Node::Bool(_)
            | Node::Word(_)
            | Node::WideWord(_)
            | Node::BigNat(_)
            | Node::Float(_)
            | Node::Double(_) => {}
        }
    }

    fn block(&mut self, body: &'a [Stmt]) {
        for stmt in body {
            match stmt {
                Stmt::Let(name, value) => {
                    self.declare(name);
                    if matches!(value.kind, Node::Parallel { sum: false, .. }) {
                        let view = match array(&value.ty) {
                            Some(Ty::U32) => Some("flat"),
                            Some(Ty::Array(t)) if **t == Ty::U32 => Some("rows"),
                            Some(Ty::Tuple(_) | Ty::U64 | Ty::F32 | Ty::F64 | Ty::Bool)
                                if self.packed =>
                            {
                                Some("packed")
                            }
                            _ => None,
                        };
                        if let Some(view) = view {
                            self.candidates.insert(name, view);
                        }
                    }
                    self.expr(value);
                }
                Stmt::Assign(a, b) => {
                    self.expr(a);
                    self.expr(b);
                }
                Stmt::Eval(e) | Stmt::Return(Some(e)) => self.expr(e),
                Stmt::Swap(a, b) => {
                    self.swaps.entry(a).or_default().push(b);
                    self.swaps.entry(b).or_default().push(a);
                }
                Stmt::If(c, a, b) => {
                    self.expr(c);
                    self.block(a);
                    self.block(b);
                }
                Stmt::For(name, lo, hi, stmts) => {
                    self.declare(name);
                    self.expr(lo);
                    self.expr(hi);
                    self.block(stmts);
                }
                Stmt::While(c, stmts) => {
                    self.expr(c);
                    self.block(stmts);
                }
                Stmt::Return(None) | Stmt::Break | Stmt::Continue => {}
            }
        }
    }
}

pub(super) fn analyze(f: &Function) -> HashMap<String, &'static str> {
    collect(f, false)
}

pub(super) fn direct(f: &Function) -> HashMap<String, &'static str> {
    collect(f, true)
}

fn collect(f: &Function, packed: bool) -> HashMap<String, &'static str> {
    let mut uses = Uses {
        packed,
        ..Uses::default()
    };
    for (name, _) in &f.params {
        uses.declare(name);
    }
    uses.block(&f.body);
    let mut blocked: Vec<_> = uses
        .swaps
        .keys()
        .copied()
        .filter(|key| !uses.candidates.contains_key(key) || uses.host.contains(key))
        .collect();
    while let Some(key) = blocked.pop() {
        if let Some(neighbors) = uses.swaps.get(key) {
            for other in neighbors {
                if uses.host.insert(*other) {
                    blocked.push(*other);
                }
            }
        }
    }
    uses.candidates
        .into_iter()
        .filter(|(k, _)| {
            !uses.host.contains(k) && (uses.inputs.contains(k) || uses.swaps.contains_key(k))
        })
        .map(|(k, v)| (k.to_owned(), v))
        .collect()
}
