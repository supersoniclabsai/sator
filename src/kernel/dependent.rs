//! Length-indexed vectors and finite indices. Check obligations on the typed
//! tree before lowering. Ordinary arrays still use their runtime checks.
//! No facts survive a potentially rebinding assignment or a swap.
use super::{Expr, Function, Module, Node, Result, Stmt, Ty};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Size {
    Literal(u32),
    Parameter(String),
    Length(String),
}

#[derive(Clone, Debug, Default)]
pub(super) struct Signature {
    pub params: Vec<Option<Size>>,
    pub result: Option<Size>,
}

impl Signature {
    pub(super) fn active(&self) -> bool {
        self.result.is_some() || self.params.iter().any(Option::is_some)
    }
    pub(super) fn validate(&self, params: &[(String, Ty)]) -> Result<()> {
        for bound in self.params.iter().chain([&self.result]).flatten() {
            if let Size::Parameter(name) = bound {
                if !params
                    .iter()
                    .zip(&self.params)
                    .any(|((k, t), b)| k == name && *t == Ty::U32 && b.is_none())
                {
                    return Err(format!(
                        "size '{name}' must name an unrefined U32 parameter"
                    ));
                }
            }
        }
        Ok(())
    }
}

#[derive(Default, Clone)]
struct Facts {
    number: Option<Size>,
    below: Option<Size>,
    length: Option<Size>,
    strict: bool,
}

impl Facts {
    fn refined(t: &Ty, n: Size) -> Self {
        if *t == Ty::U32 {
            Self {
                below: Some(n),
                ..Self::default()
            }
        } else {
            Self {
                length: Some(n),
                strict: true,
                ..Self::default()
            }
        }
    }
    fn proves(&self, t: &Ty, n: &Size) -> bool {
        if *t != Ty::U32 {
            return self.length.as_ref() == Some(n);
        }
        self.below.as_ref() == Some(n)
            || matches!((&self.number,n),(Some(Size::Literal(x)),Size::Literal(y)) if x<y)
            || matches!((&self.below,n),(Some(Size::Literal(x)),Size::Literal(y)) if x<=y)
    }
}

// Precompute write sets so facts used on a loop's first iteration also hold
// after each back edge. An element store cannot change a slice length.
fn writes(body: &[Stmt], set: &mut HashSet<String>) {
    for stmt in body {
        match stmt {
            Stmt::Assign(
                Expr {
                    kind: Node::Var(k), ..
                },
                _,
            ) => {
                set.insert(k.clone());
            }
            Stmt::Swap(a, b) => {
                set.insert(a.clone());
                set.insert(b.clone());
            }
            Stmt::If(_, a, b) => {
                writes(a, set);
                writes(b, set);
            }
            Stmt::While(_, b) | Stmt::For(_, _, _, b) => writes(b, set),
            _ => {}
        }
    }
}

struct Context<'a> {
    module: &'a Module,
    current: &'a Function,
    unstable: HashSet<String>,
    locals: HashMap<String, Facts>,
}

impl Context<'_> {
    fn bind(&mut self, key: &str, t: &Ty, mut facts: Facts) {
        if self.unstable.contains(key) {
            return;
        }
        if *t == Ty::U32 && facts.number.is_none() {
            facts.number = Some(Size::Parameter(key.into()));
        }
        if matches!(t, Ty::Array(_) | Ty::Mut(_)) && facts.length.is_none() {
            facts.length = Some(Size::Length(key.into()));
        }
        self.locals.insert(key.into(), facts);
    }
    fn call(&self, id: usize, inputs: &[Expr], index: Option<Facts>) -> Result<Facts> {
        let f = &self.module.functions[id];
        let mut args = Vec::with_capacity(f.params.len());
        args.extend(index);
        for a in inputs {
            args.push(self.expr(a)?);
        }
        let resolve = |bound: &Size| -> Result<Size> {
            match bound {
                Size::Literal(n) => Ok(Size::Literal(*n)),
                Size::Parameter(k) => f
                    .params
                    .iter()
                    .position(|(key, _)| key == k)
                    .and_then(|i| args[i].number.clone())
                    .ok_or_else(|| {
                        format!("cannot establish stable size '{k}' in call to {}", f.name)
                    }),
                Size::Length(_) => Err("invalid signature size".into()),
            }
        };
        for (((name, t), bound), actual) in f.params.iter().zip(&f.signature.params).zip(&args) {
            if let Some(b) = bound {
                let n = resolve(b)?;
                if !actual.proves(t, &n) {
                    return Err(format!(
                        "cannot prove {} for parameter '{name}' of {} with bound {b:?}",
                        if *t == Ty::U32 {
                            "index in range"
                        } else {
                            "vector length"
                        },
                        f.name
                    ));
                }
            }
        }
        match &f.signature.result {
            Some(b) => Ok(Facts::refined(&f.ret, resolve(b)?)),
            None => Ok(Facts::default()),
        }
    }
    fn expr(&self, e: &Expr) -> Result<Facts> {
        let mut out = Facts::default();
        match &e.kind {
            Node::Var(k) => out = self.locals.get(k).cloned().unwrap_or_default(),
            Node::Word(x) => out.number = Some(Size::Literal(*x)),
            Node::WideWord(_)
            | Node::BigNat(_)
            | Node::Float(_)
            | Node::Double(_)
            | Node::Bool(_) => {}
            Node::Field(x, _) | Node::Unary(_, x) => {
                self.expr(x)?;
            }
            Node::Binary(_, x, y) => {
                self.expr(x)?;
                self.expr(y)?;
            }
            Node::Index(x, y) => {
                let array = self.expr(x)?;
                let i = self.expr(y)?;
                if array.strict && !array.length.is_some_and(|n| i.proves(&Ty::U32, &n)) {
                    return Err(
                        "vector index requires a proof of its bound (Fin or a bounded loop)".into(),
                    );
                }
            }
            Node::Call(id, args) => return self.call(*id, args, None),
            Node::Builtin(op, args) => {
                let mut a = args.iter().map(|x| self.expr(x));
                let first = a.next().transpose()?.unwrap_or_default();
                for v in a {
                    v?;
                }
                match op.as_str() {
                    "len" => out.number = first.length,
                    "buffer" => out.length = first.number,
                    _ => {}
                }
            }
            Node::Parallel {
                sum,
                count,
                worker,
                args,
            } => {
                let n = self.expr(count)?.number;
                self.call(
                    *worker,
                    args,
                    Some(Facts {
                        below: n.clone(),
                        ..Facts::default()
                    }),
                )?;
                if !sum {
                    out.length = n;
                }
            }
        }
        Ok(out)
    }
    fn block(&mut self, body: &[Stmt]) -> Result<()> {
        let mut here = Vec::new();
        for stmt in body {
            match stmt {
                Stmt::Let(k, x) => {
                    let facts = self.expr(x)?;
                    self.bind(k, &x.ty, facts);
                    here.push(k);
                }
                Stmt::Assign(a, b) => {
                    self.expr(a)?;
                    self.expr(b)?;
                }
                Stmt::Eval(x) => {
                    self.expr(x)?;
                }
                Stmt::Return(Some(x)) => {
                    let value = self.expr(x)?;
                    if let Some(n) = &self.current.signature.result {
                        if !value.proves(&x.ty, n) {
                            return Err(format!("cannot prove result bound {n:?}"));
                        }
                    }
                }
                Stmt::If(c, y, n) => {
                    self.expr(c)?;
                    self.block(y)?;
                    self.block(n)?;
                }
                Stmt::While(c, b) => {
                    self.expr(c)?;
                    self.block(b)?;
                }
                Stmt::For(k, a, b, body) => {
                    self.expr(a)?;
                    let below = self.expr(b)?.number;
                    self.bind(
                        k,
                        &Ty::U32,
                        Facts {
                            below,
                            ..Facts::default()
                        },
                    );
                    self.block(body)?;
                    self.locals.remove(k);
                }
                Stmt::Swap(..) | Stmt::Return(None) | Stmt::Break | Stmt::Continue => {}
            }
        }
        for k in here {
            self.locals.remove(k);
        }
        Ok(())
    }
}

pub(super) fn check(module: &Module, f: &Function) -> Result<()> {
    let mut ctx = Context {
        module,
        current: f,
        unstable: HashSet::new(),
        locals: HashMap::new(),
    };
    writes(&f.body, &mut ctx.unstable);
    for ((k, t), bound) in f.params.iter().zip(&f.signature.params) {
        if ctx.unstable.contains(k)
            && (bound.is_some()
                || f.signature
                    .params
                    .iter()
                    .chain([&f.signature.result])
                    .flatten()
                    .any(|s| matches!(s,Size::Parameter(name) if name==k)))
        {
            return Err(format!("dependent parameter '{k}' cannot be rebound"));
        }
        ctx.bind(
            k,
            t,
            bound
                .as_ref()
                .map(|n| Facts::refined(t, n.clone()))
                .unwrap_or_default(),
        );
    }
    ctx.block(&f.body)
}

pub(super) fn active(module: &Module) -> bool {
    module.functions.iter().any(|f| f.signature.active())
}
