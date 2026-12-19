//! Scoped registers, control flow and acyclic inlining.
use super::compact::Width;
use super::{dimensions, fields, Emitter, Expr, Frame, Node, Result, Size, Stmt, Ty, Value, Words};

impl Emitter<'_> {
    fn allocate(&mut self, ty: &Ty) -> Result<Words> {
        let n = if *ty == Ty::Unit { 0 } else { fields(ty)? };
        Ok((0..n).map(|_| self.registers.word()).collect())
    }

    pub(super) fn lookup(&self, key: &str) -> Result<Value> {
        self.frame
            .locals
            .get(key)
            .map(|(v, _)| v.clone())
            .ok_or_else(|| "missing PTX local".into())
    }

    fn declare(&mut self, key: &str, value: Value) {
        self.frame.scope.push(key.to_owned());
        self.frame
            .locals
            .insert(key.to_owned(), (value, self.frame.depth));
    }

    fn copy(&mut self, dst: &[String], src: &[String]) -> Result<()> {
        if dst.len() != src.len() {
            return Err("mismatched PTX copy".into());
        }
        // A tuple expression may re-use the very registers that it replaces.
        // Snapshot all aliased sources before the first write.
        let mut saved = Vec::with_capacity(dst.len());
        for x in src {
            saved.push(if dst.contains(x) {
                self.word("mov.b32", x)?
            } else {
                x.clone()
            });
        }
        for (d, v) in dst.iter().zip(saved) {
            self.line(format_args!("mov.b32 {d}, {v};"))?;
        }
        Ok(())
    }

    fn own(&mut self, v: Value) -> Result<Value> {
        match v {
            Value::Data(words) => {
                let dst: Words = (0..words.len()).map(|_| self.registers.word()).collect();
                self.copy(&dst, &words)?;
                Ok(Value::Data(dst))
            }
            view => Ok(view),
        }
    }

    fn swap_pair(&mut self, x: &str, y: &str, wide: bool) -> Result<()> {
        if wide {
            let tmp = self.wide("mov.u64", x)?;
            self.line(format_args!("mov.u64 {x}, {y};"))?;
            self.line(format_args!("mov.u64 {y}, {tmp};"))
        } else {
            let tmp = self.word("mov.b32", x)?;
            self.line(format_args!("mov.b32 {x}, {y};"))?;
            self.line(format_args!("mov.b32 {y}, {tmp};"))
        }
    }

    fn exchange(&mut self, a: &str, b: &str) -> Result<()> {
        match (self.lookup(a)?, self.lookup(b)?) {
            (Value::Data(x), Value::Data(y)) if x.len() == y.len() => {
                for (left, right) in x.iter().zip(y) {
                    self.swap_pair(left, &right, false)?;
                }
                Ok(())
            }
            (Value::Slice(x), Value::Slice(y))
                if x.private
                    && y.private
                    && x.step == y.step
                    && self.frame.locals[a].1 == self.frame.locals[b].1 =>
            {
                self.compaction.record(x.packing, Width::Word)?;
                self.compaction.record(y.packing, Width::Word)?;
                self.swap_pair(&x.ptr, &y.ptr, true)?;
                self.swap_pair(&x.len, &y.len, false)
            }
            _ => Err("GPU swap cannot move a buffer outside its lifetime".into()),
        }
    }

    fn branch_false(&mut self, c: &Expr, otherwise: usize) -> Result<()> {
        let value = self.expr(c)?.scalar()?;
        let skip = self.pred("eq.u32", format_args!("{value}, 0"))?;
        self.line(format_args!("@{skip} bra L{otherwise};"))
    }

    pub(super) fn select(
        &mut self,
        cond: &Expr,
        yes: Option<&Expr>,
        no: Option<&Expr>,
        t: &Ty,
    ) -> Result<Value> {
        let otherwise = self.registers.label();
        let done = self.registers.label();
        let dst = self.allocate(t)?;
        self.branch_false(cond, otherwise)?;
        let first = if let Some(e) = yes {
            self.expr(e)?.data()?
        } else {
            vec!["1".into()]
        };
        self.copy(&dst, &first)?;
        self.line(format_args!("bra L{done};\nL{otherwise}:"))?;
        let second = if let Some(e) = no {
            self.expr(e)?.data()?
        } else {
            vec!["0".into()]
        };
        self.copy(&dst, &second)?;
        self.line(format_args!("L{done}:"))?;
        Ok(Value::Data(dst))
    }

    // Each invocation reads its own bound arguments. Branch out of the
    // entire lane on overflow, including from an inlined helper.
    fn dimension(&mut self, size: &Size) -> Result<String> {
        match size {
            Size::Literal(n) => Ok(n.to_string()),
            Size::Parameter(key) => self.lookup(key)?.scalar(),
            Size::Length(key) => Ok(self.lookup(key)?.slice()?.len),
            Size::Add(a, b) => {
                let x = self.dimension(a)?;
                let y = self.dimension(b)?;
                let low = self.word("add.u32", format_args!("{x}, {y}"))?;
                let carry = self.pred("lt.u32", format_args!("{low}, {x}"))?;
                self.line(format_args!("@{carry} bra DIMENSION_OVERFLOW;"))?;
                Ok(low)
            }
            Size::Mul(a, b) => {
                let x = self.dimension(a)?;
                let y = self.dimension(b)?;
                let product = self.wide("mul.wide.u32", format_args!("{x}, {y}"))?;
                let bad = self.pred("gt.u64", format_args!("{product}, 4294967295"))?;
                self.line(format_args!("@{bad} bra DIMENSION_OVERFLOW;"))?;
                self.word("cvt.u32.u64", product)
            }
        }
    }

    pub(super) fn invoke(&mut self, id: usize, values: Vec<Value>) -> Result<Value> {
        self.calls += 1;
        self.depth += 1;
        if self.calls > 4096 || self.depth > 64 || self.plan.storage[id].outline {
            return Err("GPU inline budget exceeded".into());
        }
        let saved = self.top;
        let parent = std::mem::take(&mut self.frame);
        let f = &self.module.functions[id];
        let row = self.plan.storage[id].row;
        let result = if row.is_some() {
            Vec::new()
        } else {
            self.allocate(&f.ret)?
        };
        self.frame = Frame {
            done: self.registers.label(),
            result,
            row,
            ..Frame::default()
        };
        if f.params.len() != values.len() {
            return Err("invalid worker argument count".into());
        }
        for ((key, _), value) in f.params.iter().zip(values) {
            let own = self.own(value)?;
            self.declare(key, own);
        }
        for size in dimensions(f) {
            self.checks_dimensions = true;
            self.dimension(size)?;
        }
        self.block(&f.body)?;
        let done = self.frame.done;
        self.line(format_args!("L{done}:"))?;
        self.top = saved;
        self.depth -= 1;
        let completed = std::mem::replace(&mut self.frame, parent);
        Ok(Value::Data(completed.result))
    }

    fn block(&mut self, b: &[Stmt]) -> Result<()> {
        self.nesting += 1;
        if self.nesting > 128 {
            return Err("GPU control nesting exceeds limit".into());
        }
        let mark = self.frame.scope.len();
        let private = self.top;
        self.frame.depth += 1;
        let mut rest = b;
        let mut checked = None;
        while let Some((stmt, tail)) = rest.split_first() {
            let previous_index = checked.take();
            if matches!(stmt, Stmt::Assign(..)) {
                let n = self.private_updates(rest)?;
                if n > 0 {
                    rest = &rest[n..];
                    continue;
                }
            }
            rest = tail;
            match stmt {
                Stmt::Let(key, e) => {
                    let value = self.expr(e)?;
                    let own = self.own(value)?;
                    self.declare(key, own);
                }
                Stmt::Assign(lhs, rhs) => {
                    let v = self.expr(rhs)?.data()?;
                    match &lhs.kind {
                        Node::Var(key) => self.copy(&self.lookup(key)?.data()?, &v)?,
                        Node::Index(base, index) => {
                            self.write_index(base, index, &v, Width::of(rhs, previous_index))?;
                            if let Node::Var(k) = &index.kind {
                                checked = Some(k.as_str());
                            }
                        }
                        _ => return Err("unsupported PTX assignment".into()),
                    }
                }
                Stmt::Eval(e) => {
                    self.expr(e)?;
                }
                Stmt::Return(ret) => {
                    if let Some(e) = ret {
                        let v = self.expr(e)?;
                        if let Some(n) = self.frame.row {
                            self.write_row(v.slice()?, n)?;
                        } else {
                            self.copy(&self.frame.result.clone(), &v.data()?)?;
                        }
                    }
                    let done = self.frame.done;
                    self.line(format_args!("bra L{done};"))?;
                }
                Stmt::If(c, yes, no) => {
                    let other = self.registers.label();
                    self.branch_false(c, other)?;
                    self.block(yes)?;
                    if no.is_empty() {
                        self.line(format_args!("L{other}:"))?;
                    } else {
                        let done = self.registers.label();
                        self.line(format_args!("bra L{done};\nL{other}:"))?;
                        self.block(no)?;
                        self.line(format_args!("L{done}:"))?;
                    }
                }
                Stmt::While(c, body) => {
                    let start = self.registers.label();
                    let end = self.registers.label();
                    self.line(format_args!("L{start}:"))?;
                    self.branch_false(c, end)?;
                    let saved = self.frame.loops.replace((start, end));
                    self.block(body)?;
                    self.frame.loops = saved;
                    self.line(format_args!("bra L{start};\nL{end}:"))?;
                }
                Stmt::For(key, lo, hi, body) => {
                    let lower = self.expr(lo)?.scalar()?;
                    let upper = self.expr(hi)?.scalar()?;
                    let i = self.word("mov.u32", lower)?;
                    let limit = self.word("mov.u32", upper)?;
                    self.declare(key, Value::Data(vec![i.clone()]));
                    let start = self.registers.label();
                    let step = self.registers.label();
                    let end = self.registers.label();
                    self.line(format_args!("L{start}:"))?;
                    let finished = self.pred("ge.u32", format_args!("{i}, {limit}"))?;
                    self.line(format_args!("@{finished} bra L{end};"))?;
                    let saved = self.frame.loops.replace((step, end));
                    self.block(body)?;
                    self.frame.loops = saved;
                    self.frame.scope.pop();
                    self.frame.locals.remove(key);
                    self.line(format_args!(
                        "L{step}:\n  add.u32 {i}, {i}, 1;\n  bra L{start};\nL{end}:"
                    ))?;
                }
                Stmt::Break | Stmt::Continue => {
                    let (step, end) = self.frame.loops.ok_or("loop control outside PTX loop")?;
                    let label = if matches!(stmt, Stmt::Break) {
                        end
                    } else {
                        step
                    };
                    self.line(format_args!("bra L{label};"))?;
                }
                Stmt::Swap(a, b) => self.exchange(a, b)?,
            }
        }
        for key in self.frame.scope.drain(mark..) {
            self.frame.locals.remove(&key);
        }
        self.top = private;
        self.frame.depth -= 1;
        self.nesting -= 1;
        Ok(())
    }
}
