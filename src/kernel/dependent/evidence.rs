//! Local Lean obligations. Names are fresh numeric identities. The only
//! terms are word operations or numbers produced by the checker itself.
use super::{HashMap, Result};
use crate::tenet::Obligations;
use std::{collections::BTreeSet, fmt::Write, sync::Arc};

#[derive(Clone, Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Term {
    Number(u32),
    Variable(usize),
    Add(Arc<Term>, Arc<Term>),
    Mul(Arc<Term>, Arc<Term>),
    Mod(Arc<Term>, Arc<Term>),
}

impl Term {
    fn within(&self, depth: usize, remaining: &mut usize) -> bool {
        if depth == 0 || *remaining == 0 {
            return false;
        }
        *remaining -= 1;
        match self {
            Self::Number(_) | Self::Variable(_) => true,
            Self::Add(a, b) | Self::Mul(a, b) | Self::Mod(a, b) => {
                a.within(depth - 1, remaining) && b.within(depth - 1, remaining)
            }
        }
    }

    // Word observations are modular, including substituted arguments.
    // A separate fit premise is needed to use an exact size operation.
    pub(super) fn binary(op: &str, a: Self, b: Self) -> Option<Self> {
        let (x, y) = (Arc::new(a), Arc::new(b));
        let t = match op {
            "+" => Self::Add(x, y),
            "*" => Self::Mul(x, y),
            "%" => Self::Mod(x, y),
            _ => return None,
        };
        t.within(40, &mut 127).then_some(t)
    }

    pub(super) fn equivalent(&self, other: &Self) -> bool {
        self.normal() == other.normal()
    }

    // Normalize for lookup, retaining the ordered input term for replay.
    fn normal(&self) -> Self {
        let (x, y) = match self {
            Self::Number(_) | Self::Variable(_) => return self.clone(),
            Self::Add(x, y) | Self::Mul(x, y) | Self::Mod(x, y) => (x.normal(), y.normal()),
        };
        if matches!(self, Self::Mod(..)) {
            return Self::Mod(Arc::new(x), Arc::new(y));
        }
        if let (Self::Number(a), Self::Number(b)) = (&x, &y) {
            return Self::Number(if matches!(self, Self::Add(..)) {
                a.wrapping_add(*b)
            } else {
                a.wrapping_mul(*b)
            });
        }
        let (a, b) = if x <= y { (x, y) } else { (y, x) };
        let (a, b) = (Arc::new(a), Arc::new(b));
        if matches!(self, Self::Add(..)) {
            Self::Add(a, b)
        } else {
            Self::Mul(a, b)
        }
    }

    fn text(&self, vars: &mut BTreeSet<usize>) -> String {
        match self {
            Self::Number(n) => n.to_string(),
            Self::Variable(i) => {
                vars.insert(*i);
                format!("x{i}")
            }
            Self::Add(a, b) => format!("(add {} {})", a.text(vars), b.text(vars)),
            Self::Mul(a, b) => format!("(mul {} {})", a.text(vars), b.text(vars)),
            Self::Mod(a, b) => format!("({} % {})", a.text(vars), b.text(vars)),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Rule {
    Index,
    Package,
    Range,
    Less,
    Greater,
    NotGe,
    NotLe,
    Remainder,
}

#[derive(Clone, Debug)]
pub(super) struct Fact(pub Term, pub Term, pub Rule);

#[derive(Default)]
pub(super) struct Scope {
    below: HashMap<(Term, Term), Rule>,
    fits: BTreeSet<Term>,
    log: Vec<Change>,
    upper: HashMap<Term, Vec<u32>>,
}

enum Change {
    Below(Term, Term),
    Fits(Term),
}

#[derive(Default)]
struct Statement {
    vars: BTreeSet<usize>,
    premises: Vec<String>,
}

impl Statement {
    fn show(&mut self, t: &Term) -> String {
        t.text(&mut self.vars)
    }

    // Each step has explicit endpoints. Even if an ordering choice or
    // arithmetic fold is wrong, Lean must check the underlying equality.
    fn normalization(&mut self, t: &Term, normal: &Term) -> String {
        let from = self.show(t);
        let to = self.show(normal);
        let proof = if t == normal {
            "rfl".into()
        } else if matches!(normal, Term::Number(_)) {
            "by decide".into()
        } else {
            let (op, x, y) = match t {
                Term::Add(a, b) => ("add", a, b),
                Term::Mul(a, b) => ("mul", a, b),
                Term::Mod(a, b) => ("mod", a, b),
                _ => unreachable!("normalized atom"),
            };
            let (a, b) = (x.normal(), y.normal());
            let rule = if op != "mod" && a > b { "flip" } else { "eq" };
            let left = self.normalization(x, &a);
            let right = self.normalization(y, &b);
            format!("{op}_{rule} {left} {right}")
        };
        format!("(show {from} = {to} from {proof})")
    }

    fn assume(&mut self, ty: String) -> String {
        let name = format!("h{}", self.premises.len());
        self.premises.push(format!(" ({name} : {ty})"));
        name
    }

    fn fit(&mut self, a: &Term, b: &Term, op: &str) -> String {
        let x = self.show(a);
        let y = self.show(b);
        self.assume(format!("{x} {op} {y} < cap"))
    }

    fn direct(&mut self, i: &Term, n: &Term, rule: Rule) -> String {
        let x = self.show(i);
        let size = self.show(n);
        let (lemma, premise) = match rule {
            Rule::Index => ("eliminate", format!("FiniteAt {x} {size}")),
            Rule::Package => ("unpack", format!("Packed {size} {x}")),
            Rule::Range => ("ranged", format!("{x} ∈ List.range {size}")),
            Rule::Less => ("less", format!("decide ({x} < {size}) = true")),
            Rule::Greater => ("greater", format!("decide ({size} > {x}) = true")),
            Rule::NotGe => ("not_ge", format!("decide ({x} ≥ {size}) = false")),
            Rule::NotLe => ("not_le", format!("decide ({size} ≤ {x}) = false")),
            Rule::Remainder => {
                let Term::Mod(dividend, _) = i else {
                    unreachable!("remainder fact")
                };
                let value = self.show(dividend);
                let h = self.assume(format!("{size} ≠ 0"));
                return format!("(remainder {value} {h})");
            }
        };
        let h = self.assume(premise);
        format!("({lemma} {h})")
    }

    fn theorem(self, id: usize, claim: String, proof: String) -> String {
        let mut out = format!("\ntheorem dependent{id}");
        if !self.vars.is_empty() {
            out.push_str(" (");
            for i in self.vars {
                let _ = write!(out, "x{i} ");
            }
            out.push_str(": Nat)");
        }
        for h in self.premises {
            out.push_str(&h);
        }
        let _ = writeln!(out, " : {claim} :=\n  {proof}\n#print axioms dependent{id}");
        out
    }
}

impl Scope {
    pub(super) fn mark(&self) -> usize {
        self.log.len()
    }

    pub(super) fn restore(&mut self, mark: usize) {
        for change in self.log.drain(mark..).rev() {
            match change {
                Change::Below(i, n) => {
                    if matches!(n, Term::Number(_)) {
                        self.upper.get_mut(&i).unwrap().pop();
                    }
                    self.below.remove(&(i, n));
                }
                Change::Fits(t) => {
                    self.fits.remove(&t);
                }
            }
        }
    }

    pub(super) fn assume(&mut self, Fact(i, n, rule): Fact) {
        let (i, n) = (i.normal(), n.normal());
        if let std::collections::hash_map::Entry::Vacant(e) =
            self.below.entry((i.clone(), n.clone()))
        {
            e.insert(rule);
            if let Term::Number(k) = n {
                let limits = self.upper.entry(i.clone()).or_default();
                limits.push(limits.last().copied().map_or(k, |x| x.min(k)));
            }
            self.log.push(Change::Below(i, n));
        }
    }
    pub(super) fn fit(&mut self, t: &Term) {
        let t = t.normal();
        if matches!(t, Term::Add(..) | Term::Mul(..)) && self.fits.insert(t.clone()) {
            self.log.push(Change::Fits(t));
        }
    }

    fn direct(&self, i: &Term, n: &Term, s: &mut Statement) -> Option<String> {
        if let (Term::Number(x), Term::Number(y)) = (i, n) {
            if x < y {
                return Some("(by decide)".into());
            }
        }
        if let Some(rule) = self.below.get(&(i.clone(), n.clone())) {
            return Some(s.direct(i, n, *rule));
        }
        if let Term::Number(y) = n {
            let k = *self.upper.get(i)?.last()?;
            if k <= *y {
                let limit = Term::Number(k);
                let h = s.direct(i, &limit, self.below[&(i.clone(), limit.clone())]);
                return Some(format!("(widen {h} (by decide))"));
            }
        }
        None
    }

    // A folded extent can still admit offsets and strided access. Restrict
    // the row count to the number of complete rows, excluding any tail.
    fn closed(&self, i: &Term, size: u32, s: &mut Statement) -> Option<String> {
        let Term::Add(left, right) = i else {
            return None;
        };
        for (base, index, rev) in [(left, right, false), (right, left, true)] {
            let mut trial = Statement::default();
            let mut proof = match base.as_ref() {
                Term::Number(offset) if *offset <= size => {
                    let n = Term::Number(size - *offset);
                    let Some(h) = self.direct(index, &n, &mut trial) else {
                        continue;
                    };
                    format!(
                        "(constant_offset (m:={offset}) (n:={size}) {h} (by decide) (by decide))"
                    )
                }
                Term::Mul(a, b) => {
                    let (row, stride, swap) = match (a.as_ref(), b.as_ref()) {
                        (Term::Number(w), r) if *w > 0 => (r, *w, true),
                        (r, Term::Number(w)) if *w > 0 => (r, *w, false),
                        _ => continue,
                    };
                    let Some(hr) = self.direct(row, &Term::Number(size / stride), &mut trial)
                    else {
                        continue;
                    };
                    let Some(hc) = self.direct(index, &Term::Number(stride), &mut trial) else {
                        continue;
                    };
                    let p = format!(
                        "(constant_matrix (n:={size}) (w:={stride}) {hr} {hc} (by decide))"
                    );
                    if swap {
                        format!("(adapt {p} (add_eq (mul_comm _ _) rfl) rfl)")
                    } else {
                        p
                    }
                }
                _ => continue,
            };
            if rev {
                proof = format!("(adapt {proof} (add_comm _ _) rfl)");
            }
            *s = trial;
            return Some(proof);
        }
        None
    }

    fn bound(&self, i: &Term, n: &Term, s: &mut Statement) -> Option<String> {
        if let Some(proof) = self.direct(i, n, s) {
            return Some(proof);
        }
        if let Term::Number(size) = n {
            return self.closed(i, *size, s);
        }
        if !self.fits.contains(n) {
            return None;
        }
        match n {
            Term::Add(a, b) => {
                for (base, len, flip) in [(a, b, false), (b, a, true)] {
                    let proof = if let Some(h) = self.direct(i, base, s) {
                        let fit = s.fit(base, len, "+");
                        Some(format!("(prefix_index {h} {fit})"))
                    } else if let Term::Add(l, r) = i {
                        let (v, rev) = if l == base {
                            (r, false)
                        } else if r == base {
                            (l, true)
                        } else {
                            continue;
                        };
                        self.direct(v, len, s).map(|h| {
                            let fit = s.fit(base, len, "+");
                            let p = format!("(offset {h} {fit})");
                            if rev {
                                format!("(adapt {p} (add_comm _ _) rfl)")
                            } else {
                                p
                            }
                        })
                    } else {
                        None
                    };
                    if let Some(p) = proof {
                        return Some(if flip {
                            format!("(adapt {p} rfl (add_comm _ _))")
                        } else {
                            p
                        });
                    }
                }
                None
            }
            Term::Mul(a, b) => {
                let Term::Add(l, r) = i else { return None };
                for (row_major, col, rev) in [(l, r, false), (r, l, true)] {
                    let Term::Mul(x, y) = row_major.as_ref() else {
                        continue;
                    };
                    for (rows, width, flip) in [(a, b, false), (b, a, true)] {
                        let (row, swap) = if y == width {
                            (x, false)
                        } else if x == width {
                            (y, true)
                        } else {
                            continue;
                        };
                        let mut trial = Statement::default();
                        let Some(hr) = self.direct(row, rows, &mut trial) else {
                            continue;
                        };
                        let Some(hc) = self.direct(col, width, &mut trial) else {
                            continue;
                        };
                        let fit = trial.fit(rows, width, "*");
                        let mut p = format!("(matrix {hr} {hc} {fit})");
                        if swap {
                            p = format!("(adapt {p} (add_eq (mul_comm _ _) rfl) rfl)");
                        }
                        if rev {
                            p = format!("(adapt {p} (add_comm _ _) rfl)");
                        }
                        if flip {
                            p = format!("(adapt {p} rfl (mul_comm _ _))");
                        }
                        *s = trial;
                        return Some(p);
                    }
                }
                None
            }
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Goal {
    Index,
    Access,
    Package,
    Shape,
}

#[derive(Clone, Debug, Default)]
pub(in crate::kernel) struct Derivations {
    text: String,
    count: usize,
}
impl Derivations {
    pub(super) fn record(&mut self, scope: &Scope, goal: Goal, i: &Term, n: &Term) -> Result<bool> {
        let mut s = Statement::default();
        let (value, bound) = (i.normal(), n.normal());
        let (kind, proof) = if matches!(goal, Goal::Shape) {
            if value != bound {
                return Ok(false);
            }
            let proof = if i == n {
                "same rfl".into()
            } else {
                let a = s.normalization(i, &value);
                let b = s.normalization(n, &bound);
                format!("normalized {a} {b}")
            };
            ("Shape", proof)
        } else {
            let Some(mut p) = scope.bound(&value, &bound, &mut s) else {
                return Ok(false);
            };
            if &value != i || &bound != n {
                let a = s.normalization(i, &value);
                let b = s.normalization(n, &bound);
                p = format!("(adapt {p} (Eq.symm {a}) (Eq.symm {b}))");
            }
            match goal {
                Goal::Index => ("FiniteAt", format!("introduce {p}")),
                Goal::Access => ("SafeAt", format!("read {p}")),
                Goal::Package => ("Packed", format!("pack {p}")),
                Goal::Shape => unreachable!(),
            }
        };
        let x = s.show(i);
        let size = s.show(n);
        let claim = if matches!(goal, Goal::Package) {
            format!("{kind} {size} {x}")
        } else {
            format!("{kind} {x} {size}")
        };
        self.text.push_str(&s.theorem(self.count, claim, proof));
        self.count += 1;
        if self.text.len() > 4 * 1024 * 1024 {
            return Err("dependent proof size limit exceeded".into());
        }
        Ok(true)
    }

    pub(in crate::kernel) fn count(&self) -> usize {
        self.count
    }
    pub(in crate::kernel) fn append(&self, proof: &mut Obligations) -> Result<()> {
        if self.count == 0 {
            return Ok(());
        }
        crate::tenet::append_module(
            &mut proof.text,
            include_str!("../../../proof/DependentTypes.lean"),
        );
        proof.text.push_str("\nopen Sator.DependentTypes\n");
        proof.text.push_str(&self.text);
        if proof.text.len() > 4 * 1024 * 1024 {
            return Err("kernel proof size limit exceeded".into());
        }
        for id in 0..self.count {
            proof.names.push(format!("dependent{id}"));
            proof.audits.push(format!("dependent{id}"));
        }
        Ok(())
    }
}
