//! Translate the body and claim independently. Only an audited Lean proof
//! permits replacing the recursive call tree with the claimed closed form.
use super::{Expr, Function, Module, Node, Result, Stmt, Ty};
use crate::tenet::Obligations;

#[derive(Clone, Debug)]
pub(super) struct Law {
    pub label: String,
    method: usize,
    script: String,
    rhs: Expr,
}

fn var(e: &Expr, key: &str) -> bool {
    matches!(&e.kind, Node::Var(s) if s == key)
}

fn binary<'a>(e: &'a Expr, op: &str) -> Option<(&'a Expr, &'a Expr)> {
    match &e.kind {
        Node::Binary(k, a, b) if k == op => Some((a, b)),
        _ => None,
    }
}

struct Recurrence<'a> {
    f: &'a Function,
    id: usize,
}

impl Recurrence<'_> {
    fn call(&self, e: &Expr, previous: bool) -> bool {
        let Node::Call(id, args) = &e.kind else {
            return false;
        };
        *id == self.id
            && args.len() == self.f.params.len()
            && args
                .iter()
                .zip(&self.f.params)
                .enumerate()
                .all(|(i, (arg, (name, _)))| {
                    if previous && i == 0 {
                        binary(arg, "-")
                            .is_some_and(|(a, b)| var(a, name) && matches!(b.kind, Node::Word(1)))
                    } else {
                        var(arg, name)
                    }
                })
    }

    // No identifier or arbitrary token from the input reaches Lean.
    fn render(&self, e: &Expr, index: &str, previous: &mut bool) -> Result<String> {
        match &e.kind {
            Node::Word(x) => Ok(x.to_string()),
            Node::Var(v) => match self.f.params.iter().position(|(k,_)| k == v) {
                Some(0) => Ok(index.into()),
                Some(i) => Ok(format!("_x{i}")),
                None => Err("induction allows only parameters".into()),
            },
            Node::Binary(op,a,b) if matches!(op.as_str(), "+"|"-"|"*") => {
                let x = self.render(a,index,previous)?;
                let y = self.render(b,index,previous)?;
                Ok(format!("({x} {op} {y})"))
            }
            Node::Call(..) if *previous && self.call(e,true) => {
                *previous = false;
                Ok("_r".into())
            }
            Node::Call(..) => Err("only one recursive call on the predecessor with unchanged captures is allowed in the step".into()),
            _ => Err("induction supports U32 addition, subtraction and multiplication".into()),
        }
    }
}

impl Law {
    pub(super) fn check(
        f: &Function,
        id: usize,
        body: &[Stmt],
        label: &str,
        eq: Expr,
        key: &str,
    ) -> Result<Self> {
        if f.ret != Ty::U32
            || f.signature.active()
            || f.params.iter().any(|(_, t)| *t != Ty::U32)
            || f.params.first().is_none_or(|(x, _)| x != key)
        {
            return Err(
                "induction requires plain U32 types and the first parameter as index".into(),
            );
        }
        let rec = Recurrence { f, id };
        let (lhs, rhs) = binary(&eq, "==")
            .filter(|(e, _)| rec.call(e, false))
            .ok_or("expected equality with this method applied to its parameters")?;
        debug_assert_eq!(lhs.ty, Ty::U32);
        let [Stmt::If(guard, yes, no), tail @ ..] = body else {
            return Err("expected zero test for induction".into());
        };
        if !binary(guard, "==").is_some_and(|(a, b)| var(a, key) && matches!(b.kind, Node::Word(0)))
        {
            return Err("induction requires an equality test against zero".into());
        }
        let step = match (no.as_slice(), tail) {
            ([], s) | (s, []) => s,
            _ => return Err("unexpected statement after induction branches".into()),
        };
        let ([Stmt::Return(Some(z))], [Stmt::Return(Some(s))]) = (yes.as_slice(), step) else {
            return Err("induction requires one return in each branch".into());
        };
        let mut previous = true;
        let step = rec.render(s, "_i", &mut previous)?;
        if previous {
            return Err("missing recursive call on the predecessor".into());
        }
        let zero = rec.render(z, "0", &mut false)?;
        let spec = rec.render(rhs, "_i", &mut false)?;
        let mut params = String::new();
        let mut args = String::new();
        for j in 1..f.params.len() {
            params.push_str(&format!(" (_x{j} : W)"));
            args.push_str(&format!(" _x{j}"));
        }
        let script = format!(
            "
def base{id}{params} : W := {zero}
def step{id}{params} (_i _r : W) : W := {step}
def spec{id}{params} (_i : W) : W := {spec}
theorem law{id}{params} (i v : W) :
    Run (base{id}{args}) (step{id}{args}) i v ↔ v = spec{id}{args} i := by
  apply verified
  · unfold base{id} spec{id}
    grind
  · intro k
    unfold step{id} spec{id}
    grind
#print axioms law{id}
"
        );
        Ok(Self {
            label: label.into(),
            method: id,
            script,
            rhs: rhs.clone(),
        })
    }
}

impl Module {
    pub fn induction(&self) -> Result<Obligations> {
        if self.laws.is_empty() {
            return Err("no induction laws in kernel module".into());
        }
        let mut text = String::from(include_str!("../../proof/Induction.lean"));
        text.push_str("\nopen Sator.Induction\n");
        for law in &self.laws {
            text.push_str(&law.script);
            if text.len() > 4 * 1024 * 1024 {
                return Err("induction script size limit exceeded".into());
            }
        }
        Ok(Obligations {
            text,
            names: self.laws.iter().map(|l| l.label.clone()).collect(),
            audits: self
                .laws
                .iter()
                .map(|l| format!("law{}", l.method))
                .collect(),
        })
    }

    pub fn induction_count(&self) -> usize {
        self.laws.len()
    }

    pub fn prove_induction(&mut self) -> Result<()> {
        self.induction()?.verify()?;
        for law in &self.laws {
            self.functions[law.method].body = vec![Stmt::Return(Some(law.rhs.clone()))];
        }
        Ok(())
    }
}
