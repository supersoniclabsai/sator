//! Dependent signatures are checked on the typed tree before lowering.
//! Dimensions have a stricter domain than data words, even in another call.
use super::{Expr, Function, Module, Node, Result, Stmt, Ty};
use std::collections::{HashMap, HashSet};

mod evidence;
pub(super) use evidence::Derivations;
use evidence::{Fact, Goal, Rule, Scope, Term};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Size {
    Literal(u32),
    Parameter(String),
    Length(String),
    Add(Box<Size>, Box<Size>),
    Mul(Box<Size>, Box<Size>),
}

impl Size {
    pub(super) fn binary(op: &str, left: Self, right: Self) -> Result<Self> {
        if let (Self::Literal(a), Self::Literal(b)) = (&left, &right) {
            let n = if op == "+" {
                a.checked_add(*b)
            } else {
                a.checked_mul(*b)
            };
            return n
                .map(Self::Literal)
                .ok_or_else(|| "constant dimension overflow".into());
        }
        let (a, b) = (Box::new(left), Box::new(right));
        Ok(if op == "+" {
            Self::Add(a, b)
        } else {
            Self::Mul(a, b)
        })
    }

    fn roots(&self, check: &mut impl FnMut(&str, bool) -> Result<()>) -> Result<()> {
        match self {
            Self::Literal(_) => Ok(()),
            Self::Parameter(key) => check(key, false),
            Self::Length(key) => check(key, true),
            Self::Add(a, b) | Self::Mul(a, b) => {
                a.roots(check)?;
                b.roots(check)
            }
        }
    }
}

#[derive(Clone, Debug)]
pub(super) enum Bound {
    Dimension(Size),
    Sigma,
}

#[derive(Clone, Debug, Default)]
pub(super) struct Signature {
    pub params: Vec<Option<Bound>>,
    pub result: Option<Bound>,
}

impl Signature {
    pub(super) fn active(&self) -> bool {
        self.result.is_some() || self.params.iter().any(Option::is_some)
    }
    fn dimensions(&self) -> impl Iterator<Item = &Size> {
        self.params
            .iter()
            .chain([&self.result])
            .flatten()
            .filter_map(|b| match b {
                Bound::Dimension(d) => Some(d),
                Bound::Sigma => None,
            })
    }
    pub(super) fn computed(&self) -> bool {
        self.dimensions()
            .any(|d| matches!(d, Size::Mul(..) | Size::Add(..)))
    }
    pub(super) fn validate(&self, params: &[(String, Ty)]) -> Result<()> {
        for d in self.dimensions() {
            d.roots(&mut |key, len| {
                let ok = params.iter().zip(&self.params).any(|((name, ty), bound)| {
                    name == key
                        && bound.is_none()
                        && if len {
                            matches!(ty, Ty::Array(_) | Ty::Mut(_))
                        } else {
                            *ty == Ty::U32
                        }
                });
                if ok {
                    Ok(())
                } else if len {
                    Err(format!(
                        "length '{key}' must name an unrefined array parameter"
                    ))
                } else {
                    Err(format!("size '{key}' must name an unrefined U32 parameter"))
                }
            })?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Default)]
struct Usage {
    rebound: bool,
    returned: bool,
}

// Associate writes and returns with lexical declarations in preorder. The
// parser prevents shadowing a live binding, but sibling scopes may reuse
// the same name. For counters are read-only and never require an entry.
fn writes<'a>(body: &'a [Stmt], live: &mut HashMap<&'a str, usize>, changed: &mut Vec<Usage>) {
    let mut here = Vec::new();
    for stmt in body {
        match stmt {
            Stmt::Let(k, _) => {
                live.insert(k, changed.len());
                here.push(k);
                changed.push(Usage::default());
            }
            Stmt::Assign(
                Expr {
                    kind: Node::Var(k), ..
                },
                _,
            ) => changed[live[k.as_str()]].rebound = true,
            Stmt::Swap(a, b) => {
                changed[live[a.as_str()]].rebound = true;
                changed[live[b.as_str()]].rebound = true;
            }
            Stmt::Return(Some(Expr {
                kind: Node::Var(k),
                ty: Ty::Array(_),
                ..
            })) => {
                changed[live[k.as_str()]].returned = true;
            }
            Stmt::If(_, a, b) => {
                writes(a, live, changed);
                writes(b, live, changed);
            }
            Stmt::While(_, b) | Stmt::For(_, _, _, b) => writes(b, live, changed),
            _ => {}
        }
    }
    for k in here {
        live.remove(k.as_str());
    }
}

// A term describes a stable U32 observation. Array lengths are independent
// of element writes. Only a checked package carries a relation between its
// projections. A bare tuple alone does not imply any inequality.
#[derive(Clone, Default)]
struct Facts {
    number: Option<Term>,
    length: Option<Term>,
    fields: Option<(Term, Term)>,
    strict: bool,
    row_length: Option<Term>,
}

impl Facts {
    fn word(x: Term) -> Self {
        Self {
            number: Some(x),
            ..Self::default()
        }
    }
}

struct Context<'a> {
    module: &'a Module,
    current: &'a Function,
    current_id: usize,
    result: Option<Contract>,
    writes: std::vec::IntoIter<Usage>,
    locals: HashMap<String, Facts>,
    scope: Scope,
    next: usize,
    proofs: &'a mut Derivations,
    remaining: usize,
}

enum Contract {
    Dimension(Term),
    Sigma,
}

impl Context<'_> {
    fn fresh(&mut self) -> Term {
        let id = self.next;
        self.next += 1;
        Term::Variable(id)
    }

    fn bind(&mut self, key: &str, t: &Ty, mut facts: Facts) {
        match t {
            Ty::U32 if facts.number.is_none() => facts.number = Some(self.fresh()),
            Ty::Array(_) | Ty::Mut(_) if facts.length.is_none() => {
                facts.length = Some(self.fresh())
            }
            Ty::Tuple(parts)
                if parts.as_slice() == [Ty::U32, Ty::U32] && facts.fields.is_none() =>
            {
                facts.fields = Some((self.fresh(), self.fresh()));
            }
            _ => {}
        }
        self.locals.insert(key.into(), facts);
    }

    fn resolve(&mut self, f: &Function, b: &Bound, args: Option<&[Facts]>) -> Result<Contract> {
        match b {
            Bound::Sigma => Ok(Contract::Sigma),
            Bound::Dimension(d) => Ok(Contract::Dimension(self.dimension(f, d, args)?)),
        }
    }

    fn dimension(&mut self, f: &Function, d: &Size, args: Option<&[Facts]>) -> Result<Term> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or("dimension substitution limit exceeded")?;
        match d {
            Size::Literal(n) => Ok(Term::Number(*n)),
            Size::Parameter(k) | Size::Length(k) => {
                let actual = match args {
                    Some(inputs) => f
                        .params
                        .iter()
                        .position(|(name, _)| name == k)
                        .and_then(|i| inputs.get(i)),
                    None => self.locals.get(k),
                };
                actual
                    .and_then(|v| {
                        if matches!(d, Size::Length(_)) {
                            v.length.clone()
                        } else {
                            v.number.clone()
                        }
                    })
                    .ok_or_else(|| {
                        format!("cannot establish stable size '{k}' in call to {}", f.name)
                    })
            }
            Size::Add(a, b) | Size::Mul(a, b) => {
                let op = if matches!(d, Size::Add(..)) { "+" } else { "*" };
                let x = self.dimension(f, a, args)?;
                let y = self.dimension(f, b, args)?;
                let expr =
                    Term::binary(op, x, y).ok_or("expanded dimension size limit exceeded")?;
                // A successful entry validates exactly its own arithmetic.
                // Substituted data arguments can still contain wrapping terms.
                if args.is_none() {
                    self.scope.fit(&expr);
                }
                Ok(expr)
            }
        }
    }

    fn given(&mut self, t: &Ty, bound: Contract) -> Facts {
        match bound {
            Contract::Sigma => {
                let (n, i) = (self.fresh(), self.fresh());
                self.scope.assume(Fact(i.clone(), n.clone(), Rule::Package));
                Facts {
                    fields: Some((n, i)),
                    ..Facts::default()
                }
            }
            Contract::Dimension(n) if *t == Ty::U32 => {
                let i = self.fresh();
                self.scope.assume(Fact(i.clone(), n, Rule::Index));
                Facts::word(i)
            }
            Contract::Dimension(n) => Facts {
                length: Some(n),
                strict: true,
                ..Facts::default()
            },
        }
    }

    fn verify(&mut self, t: &Ty, actual: &Facts, b: &Contract) -> Result<bool> {
        match b {
            Contract::Sigma => match &actual.fields {
                Some((n, i)) => self.proofs.record(&self.scope, Goal::Package, i, n),
                None => Ok(false),
            },
            Contract::Dimension(n) if *t == Ty::U32 => match &actual.number {
                Some(i) => self.proofs.record(&self.scope, Goal::Index, i, n),
                None => Ok(false),
            },
            Contract::Dimension(n) => match &actual.length {
                Some(length) => self.proofs.record(&self.scope, Goal::Shape, length, n),
                None => Ok(false),
            },
        }
    }

    fn call(&mut self, id: usize, inputs: &[Expr], index: Option<Facts>) -> Result<Facts> {
        let f = &self.module.functions[id];
        let mut args = Vec::with_capacity(f.params.len());
        let parallel = index.is_some();
        args.extend(index);
        for a in inputs {
            args.push(self.expr(a)?);
        }
        for (((name, t), bound), actual) in f.params.iter().zip(&f.signature.params).zip(&args) {
            if let Some(b) = bound {
                let requirement = self.resolve(f, b, Some(&args))?;
                if !self.verify(t, actual, &requirement)? {
                    let kind = match t {
                        Ty::U32 => "index in range",
                        Ty::Tuple(_) => "dependent pair",
                        _ => "vector length",
                    };
                    return Err(format!(
                        "cannot prove {kind} for parameter '{name}' of {} with bound {b:?}",
                        f.name
                    ));
                }
            }
        }
        if let Some(b) = &f.signature.result {
            let contract = self.resolve(f, b, Some(&args))?;
            // A completed direct call has passed its own preflight. A map
            // may have no lanes, and a bare parameter is only a word.
            if !parallel && matches!(b, Bound::Dimension(Size::Mul(..) | Size::Add(..))) {
                if let Contract::Dimension(n) = &contract {
                    self.scope.fit(n);
                }
            }
            Ok(self.given(&f.ret, contract))
        } else {
            Ok(Facts::default())
        }
    }

    // Only stable observations may be matched across expressions. Never
    // equate two calls or two loads merely because their text agrees.
    fn stable(&self, e: &Expr) -> Option<Term> {
        if e.ty != Ty::U32 {
            return None;
        }
        match &e.kind {
            Node::Var(k) => self.locals.get(k)?.number.clone(),
            Node::Word(n) => Some(Term::Number(*n)),
            Node::Field(x, j) => {
                let Node::Var(k) = &x.kind else { return None };
                let (a, b) = self.locals.get(k)?.fields.as_ref()?;
                Some(if *j == 0 { a.clone() } else { b.clone() })
            }
            Node::Builtin(name, args) if name == "len" => {
                let Node::Var(k) = &args[0].kind else {
                    return None;
                };
                self.locals.get(k)?.length.clone()
            }
            Node::Binary(op, a, b) if matches!(op.as_str(), "+" | "*" | "%") => {
                Term::binary(op, self.stable(a)?, self.stable(b)?)
            }
            _ => None,
        }
    }

    fn assume(&mut self, e: &Expr, positive: bool) {
        if let Node::Unary(op, child) = &e.kind {
            if op == "!" {
                self.assume(child, !positive);
            }
            return;
        }
        let Node::Binary(op, a, b) = &e.kind else {
            return;
        };
        let (lo, hi, rule) = match (op.as_str(), positive) {
            ("&&", true) | ("||", false) => {
                self.assume(a, positive);
                self.assume(b, positive);
                return;
            }
            ("<", true) => (a, b, Rule::Less),
            (">", true) => (b, a, Rule::Greater),
            (">=", false) => (a, b, Rule::NotGe),
            ("<=", false) => (b, a, Rule::NotLe),
            _ => return,
        };
        if let (Some(i), Some(n)) = (self.stable(lo), self.stable(hi)) {
            self.scope.assume(Fact(i, n, rule));
        }
    }

    fn branch(&mut self, cond: &Expr, truth: bool, body: &[Stmt]) -> Result<()> {
        let start = self.scope.mark();
        self.assume(cond, truth);
        self.block(body)?;
        self.scope.restore(start);
        Ok(())
    }

    fn conditional(&mut self, cond: &Expr, truth: bool, argument: &Expr) -> Result<()> {
        let start = self.scope.mark();
        self.assume(cond, truth);
        self.expr(argument)?;
        self.scope.restore(start);
        Ok(())
    }

    fn expr(&mut self, e: &Expr) -> Result<Facts> {
        let mut out = Facts::default();
        // Either direct recursive call can run first. Check both from
        // the fork point, even if the runtime selects sequential execution.
        if let Some((l, r)) = super::recursive::siblings(e, self.current_id, self.current) {
            let start = self.scope.mark();
            for child in [l, r] {
                self.expr(child)?;
                self.scope.restore(start);
            }
            return Ok(out);
        }
        match &e.kind {
            Node::Var(k) => out = self.locals.get(k).cloned().unwrap_or_default(),
            Node::Word(x) if e.ty == Ty::U32 => out.number = Some(Term::Number(*x)),
            Node::Word(_)
            | Node::WideWord(_)
            | Node::BigNat(_)
            | Node::Float(_)
            | Node::Double(_)
            | Node::Bool(_) => {}
            Node::Field(x, j) => {
                if let Some((a, b)) = self.expr(x)?.fields {
                    out.number = Some(if *j == 0 { a } else { b });
                }
            }
            Node::Unary(_, x) => {
                self.expr(x)?;
            }
            Node::Binary(op, x, y) if matches!(op.as_str(), "&&" | "||") => {
                self.expr(x)?;
                self.conditional(x, op == "&&", y)?;
            }
            Node::Binary(op, x, y) => {
                let a = self.expr(x)?.number;
                let b = self.expr(y)?.number;
                if e.ty == Ty::U32 {
                    if let Some(y) = b {
                        if op == "%" {
                            let dividend = a.unwrap_or_else(|| self.fresh());
                            if let Some(i) = Term::binary(op, dividend, y.clone()) {
                                self.scope.assume(Fact(i.clone(), y, Rule::Remainder));
                                out.number = Some(i);
                            }
                        } else if let Some(x) = a {
                            out.number = Term::binary(op, x, y);
                        }
                    }
                }
            }
            Node::Index(a, i) => {
                let array = self.expr(a)?;
                let index = self.expr(i)?;
                if let Some(n) = array.row_length {
                    out.length = Some(n);
                    out.strict = true;
                }
                if array.strict {
                    if let (Some(x), Some(n)) = (&index.number, &array.length) {
                        if self.proofs.record(&self.scope, Goal::Access, x, n)? {
                            return Ok(out);
                        }
                    }
                    return Err("vector index requires a proof of its bound (Fin, a guard or a bounded loop)".into());
                }
            }
            Node::Call(id, args) => return self.call(*id, args, None),
            Node::Builtin(op, args) if op == "select" => {
                self.expr(&args[0])?;
                self.conditional(&args[0], true, &args[1])?;
                self.conditional(&args[0], false, &args[2])?;
            }
            Node::Builtin(op, args) => {
                let inputs = args
                    .iter()
                    .map(|x| self.expr(x))
                    .collect::<Result<Vec<_>>>()?;
                match op.as_str() {
                    "len" => out.number = inputs[0].length.clone(),
                    "buffer" => out.length = inputs[0].number.clone(),
                    "pack" if inputs.len() == 2 => {
                        out.fields = inputs[0].number.clone().zip(inputs[1].number.clone());
                    }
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
                let i = self.fresh();
                if let Some(size) = &n {
                    self.scope
                        .assume(Fact(i.clone(), size.clone(), Rule::Range));
                }
                let item = self.call(*worker, args, Some(Facts::word(i)))?;
                if !sum {
                    out.length = n;
                    if item.strict {
                        let f = &self.module.functions[*worker];
                        if let Some(Bound::Dimension(size)) = &f.signature.result {
                            size.roots(&mut |name, _| {
                                if name == f.params[0].0 {
                                    Err("a vector map requires a uniform row length".into())
                                } else {
                                    Ok(())
                                }
                            })?;
                        }
                        out.row_length = item.length;
                    }
                }
            }
        }
        Ok(out)
    }

    fn block(&mut self, body: &[Stmt]) -> Result<()> {
        let start = self.scope.mark();
        let mut here = Vec::new();
        for stmt in body {
            match stmt {
                Stmt::Let(k, x) => {
                    let mut facts = self.expr(x)?;
                    let usage = self
                        .writes
                        .next()
                        .ok_or("missing binding in write analysis")?;
                    // Check the buffer throughout construction, including
                    // edits before the branch that returns it. The return
                    // itself emits the proof for the original shape terms.
                    if usage.returned {
                        if let Some(Contract::Dimension(n)) = &self.result {
                            if !facts.length.as_ref().is_some_and(|v| v.equivalent(n)) {
                                return Err(format!("cannot prove result bound for '{k}'"));
                            }
                            facts.strict = true;
                        }
                    }
                    if usage.rebound {
                        if facts.strict || facts.row_length.is_some() {
                            return Err(format!("dependent vector '{k}' cannot be rebound"));
                        }
                    } else {
                        self.bind(k, &x.ty, facts);
                        here.push(k);
                    }
                }
                Stmt::Assign(a, b) => {
                    // All backends evaluate the value before the place.
                    // A check in the destination cannot justify this load.
                    let value = self.expr(b)?;
                    self.expr(a)?;
                    if (value.strict || value.row_length.is_some())
                        && matches!(a.kind, Node::Var(_))
                    {
                        return Err("dependent vector requires a stable binding".into());
                    }
                }
                Stmt::Eval(x) => {
                    self.expr(x)?;
                }
                Stmt::Return(Some(x)) => {
                    let value = self.expr(x)?;
                    if let Some(n) = self.result.take() {
                        if !self.verify(&x.ty, &value, &n)? {
                            return Err(format!(
                                "cannot prove result bound {:?}",
                                self.current.signature.result
                            ));
                        }
                        self.result = Some(n);
                    }
                }
                Stmt::If(c, y, n) => {
                    self.expr(c)?;
                    self.branch(c, true, y)?;
                    self.branch(c, false, n)?;
                }
                Stmt::While(c, b) => {
                    self.expr(c)?;
                    self.branch(c, true, b)?;
                }
                Stmt::For(k, a, b, body) => {
                    self.expr(a)?;
                    let limit = self.expr(b)?.number;
                    let counter = self.fresh();
                    let mark = self.scope.mark();
                    if let Some(n) = limit {
                        self.scope.assume(Fact(counter.clone(), n, Rule::Range));
                    }
                    self.bind(k, &Ty::U32, Facts::word(counter));
                    self.block(body)?;
                    self.locals.remove(k);
                    self.scope.restore(mark);
                }
                Stmt::Swap(..) | Stmt::Return(None) | Stmt::Break | Stmt::Continue => {}
            }
        }
        for k in here {
            self.locals.remove(k);
        }
        self.scope.restore(start);
        Ok(())
    }
}

pub(super) fn check(module: &Module, id: usize, proofs: &mut Derivations) -> Result<()> {
    let f = &module.functions[id];
    let mut live = f
        .params
        .iter()
        .enumerate()
        .map(|(i, (k, _))| (k.as_str(), i))
        .collect();
    let mut changed = vec![Usage::default(); f.params.len()];
    writes(&f.body, &mut live, &mut changed);
    let locals = changed.split_off(f.params.len());
    let mut ctx = Context {
        module,
        current: f,
        current_id: id,
        proofs,
        result: None,
        writes: locals.into_iter(),
        locals: HashMap::new(),
        scope: Scope::default(),
        next: 0,
        remaining: 1 << 18,
    };
    let mut roots = HashSet::new();
    for d in f.signature.dimensions() {
        d.roots(&mut |key, _| {
            roots.insert(key.to_owned());
            Ok(())
        })?;
    }
    // Install independent parameters first, allowing the lane to depend
    // on a later count without referring to another refinement.
    for (((k, t), bound), usage) in f.params.iter().zip(&f.signature.params).zip(changed) {
        let unstable = usage.rebound;
        if unstable && (bound.is_some() || roots.contains(k)) {
            return Err(format!("dependent parameter '{k}' cannot be rebound"));
        }
        if bound.is_none() && !unstable {
            ctx.bind(k, t, Facts::default());
        }
    }
    for ((k, t), bound) in f.params.iter().zip(&f.signature.params) {
        if let Some(b) = bound {
            let contract = ctx.resolve(f, b, None)?;
            let value = ctx.given(t, contract);
            ctx.bind(k, t, value);
        }
    }
    if let Some(b) = &f.signature.result {
        ctx.result = Some(ctx.resolve(f, b, None)?);
    }
    ctx.block(&f.body)?;
    if ctx.writes.next().is_some() {
        return Err("unused binding in write analysis".into());
    }
    Ok(())
}

pub(super) fn active(module: &Module) -> bool {
    module.functions.iter().any(|f| f.signature.active())
}
