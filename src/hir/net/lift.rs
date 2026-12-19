//! Compact the common free variables of each lifted branch. A nested
//! branch has already been lifted, so visit just its guard and arguments.

use super::{Body, Expr, Function, Id, Kind, Result};

struct Arm {
    body: Vec<Expr>,
    ret: Kind,
    result: Id,
}

impl Arm {
    fn references(&mut self, mut visit: impl FnMut(&mut Id) -> Result<()>) -> Result<()> {
        for expr in &mut self.body {
            match expr {
                Expr::Word(_) | Expr::Bit(_) => {}
                Expr::Binary(_, a, b) | Expr::Apply(a, b) => {
                    visit(a)?;
                    visit(b)?;
                }
                Expr::Select(c, a, b) => {
                    visit(c)?;
                    visit(a)?;
                    visit(b)?;
                }
                Expr::Call(_, args) | Expr::Bind(_, args) => {
                    args.iter_mut().try_for_each(&mut visit)?
                }
                Expr::Branch { guard, args, .. } => {
                    visit(guard)?;
                    args.iter_mut().try_for_each(&mut visit)?;
                }
            }
        }
        visit(&mut self.result)
    }
}

impl Body<'_, '_> {
    fn arm(&mut self, depth: usize) -> Result<Arm> {
        let start = self.code.len();
        let base = self.types.len();
        let result = self.block(depth)?;
        let ret = self.types[result];
        self.types.truncate(base);
        Ok(Arm {
            body: self.code.split_off(start),
            ret,
            result,
        })
    }

    pub(super) fn branch(&mut self, depth: usize, pos: usize) -> Result<Id> {
        let guard = self.expr(1, depth)?;
        if self.types[guard] != Kind::Bit {
            return Err(self.input.source.error(pos, "if condition must be Bool"));
        }
        self.input.newline()?;
        let mut yes = self.arm(depth)?;
        self.input.require("else")?;
        self.input.newline()?;
        let mut no = self.arm(depth)?;
        self.input.require("end")?;
        if yes.ret != no.ret {
            return Err(self
                .input
                .source
                .error(pos, "if branches must have the same type"));
        }
        let ret = yes.ret;
        let base = self.types.len();
        let mut args = Vec::new();
        for arm in [&mut yes, &mut no] {
            arm.references(|id| {
                if *id < base && !args.contains(id) {
                    if args.len() == 15 {
                        return Err(self
                            .input
                            .source
                            .error(pos, "net branches use at most 15 outer values"));
                    }
                    args.push(*id);
                }
                Ok(())
            })?;
        }
        self.charge(2 * (1 + args.len()))?;
        args.sort_unstable();
        let first = self.book.methods.len() + self.arms.len();
        for mut arm in [yes, no] {
            arm.references(|id| {
                *id = if *id < base {
                    // The first pass visited this exact operand, and both
                    // passes exclude method ids. No default slot exists.
                    args.binary_search(id)
                        .map_err(|_| self.input.source.error(pos, "missing free net operand"))?
                } else {
                    args.len() + (*id - base)
                };
                Ok(())
            })?;
            let id = self.book.methods.len() + self.arms.len();
            self.arms.push(Function {
                name: format!("__st_arm_{id}"),
                params: args
                    .iter()
                    .enumerate()
                    .map(|(i, &arg)| (format!("capture{i}"), self.types[arg]))
                    .collect(),
                ret,
                body: arm.body,
                result: arm.result,
            });
        }
        self.emit(
            Expr::Branch {
                guard,
                yes: first,
                no: first + 1,
                args,
            },
            ret,
        )
    }
}
