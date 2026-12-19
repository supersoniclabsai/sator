//! Collect host and worker closures separately. A function reachable from
//! both receives distinct host and device definitions. Device scratch is
//! bounded by a conservative sum over the longest call chain.

use super::{
    array, fields, storage_words, BTreeSet, Expr, Function, Module, Node, Result, Stmt, Ty,
    PRIVATE_WORDS,
};
use std::collections::HashMap;

#[derive(Default)]
pub(super) struct Storage {
    pub row: Option<usize>,
    pub external: Vec<(Ty, usize)>,
    pub words: usize,
    pub mentions: HashMap<String, usize>,
    pub resident: HashMap<String, &'static str>,
    pub outline: bool,
}

fn buffer(value: &Expr) -> Option<(&Ty, usize)> {
    let Node::Builtin(name, args) = &value.kind else {
        return None;
    };
    if name != "buffer" {
        return None;
    }
    let Node::Word(size) = args[0].kind else {
        return None;
    };
    Some((&args[1].ty, size as usize))
}

#[derive(Default)]
struct Use {
    calls: Vec<usize>,
    parallel: Vec<usize>,
    scratch: usize,
    dynamic: bool,
    early_returns: usize,
    swaps: usize,
    mentions: HashMap<String, usize>,
}

impl Use {
    fn expr(&mut self, e: &Expr) -> Result<()> {
        match &e.kind {
            Node::Var(key) => *self.mentions.entry(key.clone()).or_default() += 1,
            Node::Unary(_, a) | Node::Field(a, _) => self.expr(a)?,
            Node::Binary(_, a, b) | Node::Index(a, b) => {
                self.expr(a)?;
                self.expr(b)?;
            }
            Node::Call(id, args) => {
                self.calls.push(*id);
                for a in args {
                    self.expr(a)?;
                }
            }
            Node::Builtin(name, args) => {
                if name == "buffer" {
                    if let Node::Word(n) = args[0].kind {
                        // A zero-length logical view still needs one
                        // backing element for a valid C++ declaration.
                        let words = (n.max(1) as usize).saturating_mul(storage_words(&args[1].ty)?);
                        self.scratch = self.scratch.saturating_add(words);
                    } else {
                        self.dynamic = true;
                    }
                }
                for a in args {
                    self.expr(a)?;
                }
            }
            Node::Parallel {
                worker,
                count,
                args,
                ..
            } => {
                self.parallel.push(*worker);
                self.expr(count)?;
                for a in args {
                    self.expr(a)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn block(&mut self, body: &[Stmt]) -> Result<()> {
        for s in body {
            match s {
                Stmt::Let(_, e) | Stmt::Eval(e) => self.expr(e)?,
                Stmt::Return(Some(e)) => {
                    self.early_returns += 1;
                    self.expr(e)?;
                }
                Stmt::Swap(a, b) => {
                    self.swaps += 1;
                    for name in [a, b] {
                        *self.mentions.entry(name.clone()).or_default() += 1;
                    }
                }
                Stmt::Assign(a, b) => {
                    if array(&a.ty).is_some() {
                        self.dynamic = true;
                    }
                    self.expr(a)?;
                    self.expr(b)?;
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
                Stmt::For(_, a, b, body) => {
                    self.expr(a)?;
                    self.expr(b)?;
                    self.block(body)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn worker_storage(&self, f: &Function) -> Result<Storage> {
        let mut storage = Storage::default();
        if array(&f.ret).is_some() {
            let Some(Stmt::Return(Some(Expr {
                kind: Node::Var(name),
                ..
            }))) = f.body.last()
            else {
                return Err("CUDA row workers must return a local buffer".into());
            };
            if self.early_returns != 1 || self.swaps != 0 {
                return Err(
                    "CUDA row workers require an unswapped buffer and one final return".into(),
                );
            }
            let row = f.body.iter().find_map(|s| match s {
                Stmt::Let(key, value) if key == name => buffer(value),
                _ => None,
            });
            let Some((Ty::U32, length @ 1..=256)) = row else {
                return Err("CUDA row workers return a fixed buffer of 1 to 256 U32s".into());
            };
            storage.row = Some(length);
        }
        for s in &f.body {
            if let Stmt::Let(_, e) = s {
                if let Some((ty, length)) = buffer(e) {
                    let words = storage_words(ty)?.saturating_mul(length);
                    if words > PRIVATE_WORDS {
                        storage.words = storage.words.saturating_add(words);
                        if storage.words > 65536 {
                            return Err(
                                "CUDA external workspace exceeds 65536 words per lane".into()
                            );
                        }
                        storage.external.push((ty.clone(), length));
                    }
                }
            }
        }
        Ok(storage)
    }
}

#[derive(Default)]
pub(super) struct Plan {
    pub host: BTreeSet<usize>,
    pub device: BTreeSet<usize>,
    pub workers: BTreeSet<usize>,
    pub storage: Vec<Storage>,
}

pub(super) fn build(module: &Module, entry: usize) -> Result<Plan> {
    let mut uses = Vec::with_capacity(module.functions.len());
    for f in &module.functions {
        let mut usage = Use::default();
        usage.block(&f.body)?;
        uses.push(usage);
    }
    let mut result = Plan::default();
    result
        .storage
        .resize_with(module.functions.len(), Storage::default);
    let mut todo = vec![entry];
    while let Some(i) = todo.pop() {
        if result.host.insert(i) {
            todo.extend(uses[i].calls.iter().copied());
            result.workers.extend(uses[i].parallel.iter().copied());
        }
    }
    if result.workers.is_empty() {
        return Err("CUDA entry must reach par_map or par_sum".into());
    }
    for &id in &result.workers {
        let f = &module.functions[id];
        if !matches!(f.params.first(), Some((_, Ty::U32)))
            || f.params.iter().any(|(_, t)| matches!(t, Ty::Mut(_)))
        {
            return Err("CUDA worker needs an index and immutable inputs".into());
        }
        result.storage[id] = uses[id].worker_storage(f)?;
        if result.storage[id].row.is_none() && !(1..=12).contains(&fields(&f.ret)?) {
            return Err("CUDA worker result exceeds 12 scalar fields".into());
        }
        todo.push(id);
    }
    let mut callers = vec![Vec::new(); module.functions.len()];
    let mut unresolved = vec![0usize; module.functions.len()];
    while let Some(id) = todo.pop() {
        if !result.device.insert(id) {
            continue;
        }
        let f = &module.functions[id];
        let u = &uses[id];
        if !u.parallel.is_empty() {
            return Err(format!("nested parallel dispatch in {}", f.name));
        }
        if u.dynamic || array(&f.ret).is_some() && result.storage[id].row.is_none() {
            return Err(format!(
                "{} needs a fixed-size private buffer that cannot escape or be rebound",
                f.name
            ));
        }
        for &callee in &u.calls {
            let storage = &result.storage[callee];
            if storage.row.is_some() || !storage.external.is_empty() {
                return Err(
                    "CUDA row and external-workspace workers cannot be device helpers".into(),
                );
            }
            todo.push(callee);
            callers[callee].push(id);
            unresolved[id] += 1;
        }
    }
    // Topological traversal avoids stack recursion for long call chains.
    todo.extend(
        result
            .device
            .iter()
            .copied()
            .filter(|&i| unresolved[i] == 0),
    );
    let mut extra = vec![0usize; module.functions.len()];
    let mut depth = vec![1usize; module.functions.len()];
    let mut expansion = vec![1usize; module.functions.len()];
    let mut seen = 0;
    while let Some(i) = todo.pop() {
        seen += 1;
        let local = uses[i].scratch.saturating_sub(result.storage[i].words);
        let total = extra[i].saturating_add(local);
        if total > PRIVATE_WORDS || depth[i] > 64 {
            return Err(format!(
                "{} exceeds CUDA private storage or call depth",
                module.functions[i].name
            ));
        }
        // Bound forced expansion even for small, repeatedly shared DAGs.
        // Count repeated edges separately, as in KernelCuda.inline_cutoff.
        if expansion[i] > 4096 {
            result.storage[i].outline = true;
            for &callee in &uses[i].calls {
                result.storage[callee].outline = true;
            }
            expansion[i] = 1;
        }
        for &caller in &callers[i] {
            expansion[caller] = (expansion[caller] + expansion[i]).min(4097);
            extra[caller] = extra[caller].max(total);
            depth[caller] = depth[caller].max(depth[i] + 1);
            unresolved[caller] -= 1;
            if unresolved[caller] == 0 {
                todo.push(caller);
            }
        }
    }
    if seen != result.device.len() {
        return Err("CUDA workers cannot contain recursive calls".into());
    }
    for &id in &result.host {
        result.storage[id].mentions = std::mem::take(&mut uses[id].mentions);
        result.storage[id].resident = super::residence::analyze(&module.functions[id]);
    }
    Ok(result)
}
