//! Structured kernels for stateful loops with owned buffers. See Kernel.lean.
//! Only the checked trees below may be passed to the host code generator.
use std::collections::HashMap;
type Result<T> = std::result::Result<T, String>;

mod cuda;
mod dependent;
mod float_evidence;
mod induction;
mod parse;
mod recursive;
mod rust;
mod scalar;
mod wasm;
pub(crate) use parse::numeric_source;
pub use parse::parse;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Ty {
    File,
    U8,
    U32,
    U64,
    I32,
    I64,
    Nat,
    F32,
    F64,
    Bool,
    Unit,
    Tuple(Vec<Ty>),
    Array(Box<Ty>),
    Mut(Box<Ty>),
}

impl Ty {
    fn signed(&self) -> bool {
        matches!(self, Self::I32 | Self::I64)
    }

    fn contains(&self, t: &Self) -> bool {
        match self {
            Self::Array(element) | Self::Mut(element) => element.contains(t),
            Self::Tuple(fields) => fields.iter().any(|f| f.contains(t)),
            _ => self == t,
        }
    }

    fn owned_value(&self) -> bool {
        !matches!(self, Self::Array(_) | Self::Mut(_)) && self.contains(&Self::Nat)
    }
}

#[derive(Clone, Debug)]
struct Expr {
    ty: Ty,
    kind: Node,
    // Only trees of unsuffixed integers can inherit a type from their use.
    contextual: bool,
}

#[derive(Clone, Debug)]
enum Node {
    Word(u32),
    WideWord(u64),
    // Decimal digits only. Smaller natural literals use Word or WideWord.
    BigNat(String),
    Float(f32),
    Double(f64),
    Bool(bool),
    Var(String),
    Unary(String, Box<Expr>),
    Binary(String, Box<Expr>, Box<Expr>),
    Index(Box<Expr>, Box<Expr>),
    Field(Box<Expr>, usize),
    Call(usize, Vec<Expr>),
    Builtin(String, Vec<Expr>),
    Parallel {
        sum: bool,
        count: Box<Expr>,
        worker: usize,
        args: Vec<Expr>,
    },
}

#[derive(Clone, Debug)]
enum Stmt {
    Let(String, Expr),
    Assign(Expr, Expr),
    Eval(Expr),
    Return(Option<Expr>),
    If(Expr, Vec<Stmt>, Vec<Stmt>),
    While(Expr, Vec<Stmt>),
    For(String, Expr, Expr, Vec<Stmt>),
    Break,
    Continue,
    Swap(String, String),
}

#[derive(Clone, Debug)]
struct Function {
    signature: dependent::Signature,
    name: String,
    params: Vec<(String, Ty)>,
    ret: Ty,
    body: Vec<Stmt>,
}

#[derive(Clone, Debug, Default)]
pub struct Module {
    has_u64: bool,
    has_nat: bool,
    has_signed: bool,
    functions: Vec<Function>,
    laws: Vec<induction::Law>,
    derivations: dependent::Derivations,
    names: HashMap<String, usize>,
}

impl Module {
    pub fn len(&self) -> usize {
        self.names.len()
    }
    pub fn is_empty(&self) -> bool {
        self.functions.is_empty()
    }
    /// Array arguments and results use files or binary streams in the host driver.
    pub(crate) fn value_entry(&self, name: &str) -> Result<bool> {
        let f = &self.functions[self.entry(name)?];
        Ok(!matches!(f.ret, Ty::Array(_))
            && f.params.iter().all(|(_, ty)| !matches!(ty, Ty::Array(_))))
    }
    fn entry(&self, name: &str) -> Result<usize> {
        self.names
            .get(name)
            .copied()
            .ok_or_else(|| format!("unknown kernel method {name}"))
    }
}
