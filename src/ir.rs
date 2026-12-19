//! Contract between elaboration, net construction and code generation.
//! A value ID is a parameter or an earlier instruction in this function.
//! See proof/Core.lean for the corresponding scalar rules.
use std::collections::HashSet;
use std::fmt;

pub type Id = usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    U32,
    Bool,
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Ty {
    pub fn accepts(self, v: u32) -> bool {
        self == Self::U32 || v <= 1
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Op {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Op {
    pub fn eval(self, a: u32, b: u32) -> u32 {
        match self {
            Self::Add => a.wrapping_add(b),
            Self::Sub => a.wrapping_sub(b),
            Self::Mul => a.wrapping_mul(b),
            Self::And => a & b,
            Self::Or => a | b,
            Self::Xor => a ^ b,
            Self::Eq => (a == b) as u32,
            Self::Ne => (a != b) as u32,
            Self::Lt => (a < b) as u32,
            Self::Le => (a <= b) as u32,
            Self::Gt => (a > b) as u32,
            Self::Ge => (a >= b) as u32,
        }
    }

    pub fn result(self, a: Ty, b: Ty) -> Result<Ty, String> {
        if a == b {
            match self {
                Self::And | Self::Or | Self::Xor => return Ok(a),
                Self::Eq | Self::Ne => return Ok(Ty::Bool),
                Self::Lt | Self::Le | Self::Gt | Self::Ge if a == Ty::U32 => return Ok(Ty::Bool),
                Self::Add | Self::Sub | Self::Mul if a == Ty::U32 => return Ok(Ty::U32),
                _ => {}
            }
        }
        Err(format!("{self:?} does not accept {a} and {b}"))
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum Inst {
    Word(u32),
    Bit(bool),
    Binary(Op, Id, Id),
    Select(Id, Id, Id),
    Call(Id, Vec<Id>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Function {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub ret: Ty,
    pub body: Vec<Inst>,
    pub result: Id,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Program {
    pub functions: Vec<Function>,
    pub laws: Vec<Function>,
}

impl Function {
    pub fn types(&self, p: &Program) -> Result<Vec<Ty>, String> {
        let mut types = Vec::with_capacity(self.params.len() + self.body.len());
        let mut names = HashSet::new();
        for (name, ty) in &self.params {
            if !names.insert(name) {
                return Err(format!("{} has duplicate parameter {name}", self.name));
            }
            types.push(*ty);
        }
        for inst in &self.body {
            let get = |id: Id| {
                types.get(id).copied().ok_or_else(|| {
                    format!(
                        "{} value {} reads unavailable value {id}",
                        self.name,
                        types.len()
                    )
                })
            };
            let t = match inst {
                Inst::Word(_) => Ty::U32,
                Inst::Bit(_) => Ty::Bool,
                Inst::Binary(op, a, b) => op.result(get(*a)?, get(*b)?)?,
                Inst::Select(c, a, b) => {
                    let t = get(*a)?;
                    if get(*c)? != Ty::Bool || t != get(*b)? {
                        return Err(format!(
                            "{} has ill-typed select at {}",
                            self.name,
                            types.len()
                        ));
                    }
                    t
                }
                Inst::Call(id, args) => {
                    let callee = p
                        .functions
                        .get(*id)
                        .ok_or_else(|| format!("{} calls missing function {id}", self.name))?;
                    if args.len() != callee.params.len() {
                        return Err(format!("wrong number of arguments to {}", callee.name));
                    }
                    for (&a, (name, t)) in args.iter().zip(&callee.params) {
                        if get(a)? != *t {
                            return Err(format!("{}.{} expects {t}", callee.name, name));
                        }
                    }
                    callee.ret
                }
            };
            types.push(t);
        }
        if types.get(self.result) != Some(&self.ret) {
            return Err(format!("{} must return a defined {}", self.name, self.ret));
        }
        Ok(types)
    }

    pub fn check_args(&self, args: &[u32]) -> Result<(), String> {
        if self.params.len() != args.len() {
            return Err(format!(
                "{} expects {} arguments",
                self.name,
                self.params.len()
            ));
        }
        for ((name, ty), &value) in self.params.iter().zip(args) {
            if !ty.accepts(value) {
                return Err(format!("{} expects {ty} for {name}", self.name));
            }
        }
        Ok(())
    }
}

impl Program {
    pub fn validate(&self) -> Result<(), String> {
        let mut names = HashSet::new();
        for f in self.functions.iter().chain(&self.laws) {
            if !names.insert(&f.name) {
                return Err(format!("duplicate definition {}", f.name));
            }
            f.types(self)?;
        }
        for f in &self.laws {
            if f.ret != Ty::Bool {
                return Err(format!("law {} must return Bool", f.name));
            }
        }
        if let Some(id) = self.cycle_member() {
            return Err(format!(
                "{} depends on a call cycle",
                self.functions[id].name
            ));
        }
        Ok(())
    }

    /// A function that depends on a call cycle, possibly transitively.
    /// Missing functions are diagnosed separately by Function::types.
    pub fn cycle_member(&self) -> Option<Id> {
        // Removing leaves gives a strictly decreasing rank along every call.
        // Iterate explicitly so a long chain cannot exhaust the host stack.
        let mut users = vec![Vec::new(); self.functions.len()];
        let mut pending = vec![0usize; self.functions.len()];
        let mut ready = Vec::new();
        for (i, f) in self.functions.iter().enumerate() {
            for inst in &f.body {
                if let Inst::Call(id, _) = inst {
                    users.get_mut(*id)?.push(i);
                    pending[i] += 1;
                }
            }
            if pending[i] == 0 {
                ready.push(i);
            }
        }
        while let Some(id) = ready.pop() {
            for &caller in &users[id] {
                pending[caller] -= 1;
                if pending[caller] == 0 {
                    ready.push(caller);
                }
            }
        }
        pending.iter().position(|&n| n != 0)
    }

    pub fn function(&self, name: &str) -> Result<&Function, String> {
        self.functions
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| format!("unknown function {name}"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn typed_output_has_valid_representation() {
        use Op::*;
        for op in [Add, Sub, Mul, And, Or, Xor, Eq, Ne, Lt, Le, Gt, Ge] {
            assert!(op.result(Ty::Bool, Ty::U32).is_err());
            for ty in [Ty::Bool, Ty::U32] {
                if let Ok(out) = op.result(ty, ty) {
                    for x in [0, 1, 2, u32::MAX].into_iter().filter(|x| ty.accepts(*x)) {
                        for y in [0, 1, 2, u32::MAX].into_iter().filter(|y| ty.accepts(*y)) {
                            assert!(out.accepts(op.eval(x, y)));
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn malformed_objects_fail_before_evaluation() {
        let mut p = Program {
            functions: vec![Function {
                name: "f".into(),
                params: vec![],
                ret: Ty::Bool,
                body: vec![Inst::Bit(true)],
                result: 0,
            }],
            laws: vec![],
        };
        assert!(p.validate().is_ok());
        for inst in [
            Inst::Word(1),
            Inst::Binary(Op::Eq, 0, 0),
            Inst::Call(99, vec![]),
            Inst::Call(0, vec![]),
            Inst::Select(1, 2, 3),
        ] {
            p.functions[0].body[0] = inst;
            assert!(p.validate().is_err());
        }
    }
}
