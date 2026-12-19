//! Turn decreasing binary recurrences into a frontier map and ordered
//! pairwise maps. Only the host may recurse above the bounded frontier.
//! See proof/OrderedTree.lean for the tagged, ragged-tree reduction.
use super::{binary, leaf, read, siblings, var, word, Expr, Function, Module, Node, Stmt, Ty};
use std::borrow::Cow;

const MAX_DEPTH: u32 = 16;

#[derive(Clone, Copy)]
enum Decrease {
    Sub(u32),
    Div(u32),
}
impl Decrease {
    fn check(x: &Expr, index: &str, threshold: u32) -> Option<Self> {
        let Node::Binary(op, n, k) = &x.kind else {
            return None;
        };
        let Node::Word(step) = k.kind else {
            return None;
        };
        if !var(n, index) {
            return None;
        }
        match op.as_str() {
            "-" if step > 0 && step - 1 <= threshold => Some(Self::Sub(step)),
            "/" if step > 1 => Some(Self::Div(step)),
            _ => None,
        }
    }

    fn apply(self, x: Expr) -> Expr {
        match self {
            Self::Sub(k) => binary("-", x, lit(k)),
            Self::Div(k) => binary("/", x, lit(k)),
        }
    }
}

struct Tree<'a> {
    guard: &'a Expr,
    threshold: u32,
    base: &'a Expr,
    prep: &'a [Stmt],
    join: &'a Expr,
    args: [&'a [Expr]; 2],
    steps: [Decrease; 2],
}

fn recognize(f: &Function, id: usize) -> Option<Tree<'_>> {
    // A frontier transition would bypass the child's dimension guards.
    if f.signature.computed() {
        return None;
    }
    let (index, Ty::U32) = f.params.first()? else {
        return None;
    };
    if !matches!(f.ret, Ty::Bool | Ty::U32 | Ty::U64 | Ty::F32 | Ty::F64) {
        return None;
    }
    let [Stmt::If(guard, yes, no), rest @ ..] = f.body.as_slice() else {
        return None;
    };
    let [Stmt::Return(Some(base))] = yes.as_slice() else {
        return None;
    };
    if !leaf(base) {
        return None;
    }
    let threshold = match &guard.kind {
        Node::Binary(op, x, k) if var(x, index) => {
            let Node::Word(c) = k.kind else { return None };
            match op.as_str() {
                "==" if c == 0 => 0,
                "<=" => c,
                "<" => c.checked_sub(1)?,
                _ => return None,
            }
        }
        _ => return None,
    };
    let body = match (rest, no.as_slice()) {
        ([], s) | (s, []) => s,
        _ => return None,
    };
    let [prep @ .., Stmt::Return(Some(join))] = body else {
        return None;
    };
    if !prep.iter().all(|s| matches!(s,Stmt::Let(_,e) if leaf(e))) {
        return None;
    }
    let (l, r) = siblings(join, id, f)?;
    let (Node::Call(_, a), Node::Call(_, b)) = (&l.kind, &r.kind) else {
        return None;
    };
    // A borrowed input remains the same view for the lifetime of the path.
    for (i, (key, ty)) in f.params.iter().enumerate() {
        if matches!(ty, Ty::Array(_)) && !(var(&a[i], key) && var(&b[i], key)) {
            return None;
        }
    }
    Some(Tree {
        guard,
        threshold,
        base,
        prep,
        join,
        args: [a, b],
        steps: [
            Decrease::check(&a[0], index, threshold)?,
            Decrease::check(&b[0], index, threshold)?,
        ],
    })
}

fn lit(v: u32) -> Expr {
    word(Node::Word(v))
}
fn named(k: &str, ty: &Ty) -> Expr {
    Expr {
        contextual: false,
        ty: ty.clone(),
        kind: Node::Var(k.into()),
    }
}
fn field(e: Expr, j: usize, ty: &Ty) -> Expr {
    Expr {
        contextual: false,
        ty: ty.clone(),
        kind: Node::Field(Box::new(e), j),
    }
}
fn cmp(op: &str, x: Expr, y: Expr) -> Expr {
    Expr {
        contextual: false,
        ty: Ty::Bool,
        kind: Node::Binary(op.into(), Box::new(x), Box::new(y)),
    }
}
fn assign(k: &str, x: Expr) -> Stmt {
    Stmt::Assign(named(k, &x.ty), x)
}
fn ret(e: Expr) -> Stmt {
    Stmt::Return(Some(e))
}
fn pack(value: Expr, depth: Expr) -> Expr {
    Expr {
        contextual: false,
        ty: Ty::Tuple(vec![value.ty.clone(), Ty::U32]),
        kind: Node::Builtin("pack".into(), vec![value, depth]),
    }
}
fn dispatch(worker: usize, count: Expr, args: Vec<Expr>, ty: &Ty) -> Expr {
    Expr {
        contextual: false,
        ty: ty.clone(),
        kind: Node::Parallel {
            worker,
            count: Box::new(count),
            args,
            sum: false,
        },
    }
}

impl Tree<'_> {
    fn lower(&self, f: &Function, first: usize) -> (Vec<Stmt>, [Function; 2]) {
        // Avoid all source identifiers in scope in the new functions.
        let mut prefix = "st_tree_".to_owned();
        while f.params.iter().any(|(k, _)| k.starts_with(&prefix))
            || self
                .prep
                .iter()
                .any(|s| matches!(s, Stmt::Let(k,_) if k.starts_with(&prefix)))
        {
            prefix.push('_');
        }
        let key = |suffix: &str| format!("{prefix}{suffix}");
        let lane = key("lane");
        let level = key("level");
        let size = key("size");
        let limit = key("limit");
        let step = key("step");
        let stride = key("stride");
        let table = key("table");
        let record = Ty::Tuple(vec![f.ret.clone(), Ty::U32]);
        let rows = Ty::Array(Box::new(record.clone()));

        // All arguments are evaluated against the same parent state.
        let transition = |args: &[Expr]| {
            let mut set = Vec::new();
            let mut save = Vec::new();
            for (j, ((name, t), x)) in f.params.iter().zip(args).enumerate() {
                if var(x, name) {
                    continue;
                }
                let tmp = key(&format!("next{j}"));
                save.push(Stmt::Let(tmp.clone(), x.clone()));
                set.push(assign(name, named(&tmp, t)));
            }
            save.extend(set);
            save
        };
        let mut right = transition(self.args[1]);
        right.push(assign(&lane, binary("-", read(&lane), read(&stride))));
        let mut descend = vec![
            Stmt::If(
                self.guard.clone(),
                vec![ret(pack(self.base.clone(), read(&step)))],
                vec![],
            ),
            Stmt::Let(
                stride.clone(),
                binary(
                    "<<",
                    lit(1),
                    binary("-", binary("-", read(&level), read(&step)), lit(1)),
                ),
            ),
        ];
        descend.extend_from_slice(self.prep);
        descend.push(Stmt::If(
            cmp("<", read(&lane), read(&stride)),
            transition(self.args[0]),
            right,
        ));
        let mut params = vec![(lane.clone(), Ty::U32), (level.clone(), Ty::U32)];
        params.extend(f.params.iter().cloned());
        let paths = Function {
            name: format!("paths_{first}"),
            signature: Default::default(),
            params,
            ret: record.clone(),
            body: vec![
                Stmt::For(step, lit(0), read(&level), descend),
                ret(pack(self.base.clone(), read(&level))),
            ],
        };

        // Paths with an early stop are replicated. A depth tag prevents
        // evaluating the user's operator on padding, even for division.
        let fetch = |i| Expr {
            contextual: false,
            ty: record.clone(),
            kind: Node::Index(Box::new(named(&table, &rows)), Box::new(i)),
        };
        let left = key("left");
        let right = key("right");
        let x = field(named(&left, &record), 0, &f.ret);
        let y = field(named(&right, &record), 0, &f.ret);
        let merged = Expr {
            contextual: false,
            ty: f.ret.clone(),
            kind: match &self.join.kind {
                Node::Binary(op, ..) => Node::Binary(op.clone(), Box::new(x), Box::new(y)),
                Node::Builtin(op, _) => Node::Builtin(op.clone(), vec![x, y]),
                _ => unreachable!(),
            },
        };
        let base = binary("*", lit(2), read(&lane));
        let merge = Function {
            name: format!("merge_{first}"),
            signature: Default::default(),
            ret: record.clone(),
            params: vec![
                (lane, Ty::U32),
                (level.clone(), Ty::U32),
                (table.clone(), rows.clone()),
            ],
            body: vec![
                Stmt::Let(left.clone(), fetch(base.clone())),
                Stmt::If(
                    cmp(
                        "<=",
                        field(named(&left, &record), 1, &Ty::U32),
                        read(&level),
                    ),
                    vec![ret(named(&left, &record))],
                    vec![],
                ),
                Stmt::Let(right, fetch(binary("+", base, lit(1)))),
                ret(pack(merged, read(&level))),
            ],
        };

        // Both child functions are monotone for live indices. Follow the
        // larger bound to obtain a safe depth for every branch. Above the
        // cutoff retain the original fork, recursively dispatching children.
        let next = word(Node::Builtin(
            "max".into(),
            self.steps.iter().map(|s| s.apply(read(&limit))).collect(),
        ));
        let mut args = vec![read(&level)];
        args.extend(f.params.iter().map(|(k, t)| named(k, t)));
        let host = vec![
            Stmt::If(self.guard.clone(), vec![ret(self.base.clone())], vec![]),
            Stmt::Let(limit.clone(), read(&f.params[0].0)),
            Stmt::Let(level.clone(), lit(0)),
            Stmt::While(
                cmp(">", read(&limit), lit(self.threshold)),
                vec![
                    Stmt::If(
                        cmp("==", read(&level), lit(MAX_DEPTH)),
                        f.body.clone(),
                        vec![],
                    ),
                    assign(&limit, next),
                    assign(&level, binary("+", read(&level), lit(1))),
                ],
            ),
            Stmt::Let(size.clone(), binary("<<", lit(1), read(&level))),
            Stmt::Let(table.clone(), dispatch(first, read(&size), args, &rows)),
            Stmt::While(
                cmp(">", read(&level), lit(0)),
                vec![
                    assign(&level, binary("-", read(&level), lit(1))),
                    assign(&size, binary("/", read(&size), lit(2))),
                    assign(
                        &table,
                        dispatch(
                            first + 1,
                            read(&size),
                            vec![read(&level), named(&table, &rows)],
                            &rows,
                        ),
                    ),
                ],
            ),
            ret(field(fetch(lit(0)), 0, &f.ret)),
        ];
        (host, [paths, merge])
    }
}

impl Module {
    pub(in crate::kernel) fn device_trees(&self) -> Cow<'_, Self> {
        let mut out = Cow::Borrowed(self);
        for (id, f) in self.functions.iter().enumerate() {
            if let Some(tree) = recognize(f, id) {
                let m = out.to_mut();
                let (body, workers) = tree.lower(f, m.functions.len());
                m.functions[id].body = body;
                m.functions.extend(workers);
            }
        }
        out
    }
}
