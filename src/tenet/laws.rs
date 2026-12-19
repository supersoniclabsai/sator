//! Exact finite proof obligations for laws with at most nine input bits.
//! A projection is allowed only when every unmasked observation is a Bool.
//! Lean checks the observations, both MIR bodies, and every truth-table row.
use super::{op_name, Function, Inst, Op, Ty};
use std::fmt::Write as _;

const MAX_BITS: u32 = 9;

pub(super) const MODEL: &str = include_str!("../../proof/TruthTable.lean");

pub(super) fn variables(f: &Function) -> String {
    let mut vars = String::from("(ρ : Env)");
    for (j, (_, ty)) in f.params.iter().enumerate() {
        if *ty == Ty::Bool {
            let _ = write!(vars, " (_h{j} : ρ {j} = 0 ∨ ρ {j} = 1)");
        }
    }
    vars
}

fn arguments(f: &Function) -> String {
    let mut args = String::from("ρ");
    for (j, (_, ty)) in f.params.iter().enumerate() {
        if *ty == Ty::Bool {
            let _ = write!(args, " _h{j}");
        }
    }
    args
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Read {
    Bool(usize),
    Mask(usize, u32, bool),
}

impl Read {
    fn argument(self, raw: bool) -> String {
        let i = match self {
            Self::Bool(i) | Self::Mask(i, ..) => i,
        };
        let value = if raw {
            format!("ρ {i}")
        } else {
            format!("Sator.TruthTable.word _i{i}")
        };
        match self {
            Self::Bool(_) => format!("({value})"),
            Self::Mask(_, m, true) => format!("({m} &&& {value})"),
            Self::Mask(_, m, false) => format!("({value} &&& {m})"),
        }
    }

    fn coverage(self, masks: &[u32]) -> String {
        match self {
            Self::Bool(i) => format!("Sator.TruthTable.bool (ρ {i}) _h{i}"),
            Self::Mask(i, m, left) => {
                let proof = if left { "read_left" } else { "read" };
                format!("Sator.TruthTable.{proof} {} {m} (ρ {i}) rfl", masks[i])
            }
        }
    }
}

/// Map each observed register to the corresponding argument of the compact
/// evaluator. Slots for other instructions use the original operation.
struct Boundary {
    args: Vec<Read>,
    slots: Vec<Option<usize>>,
}

impl Boundary {
    fn observe(&mut self, dst: usize, read: Read) {
        let slot = self
            .args
            .iter()
            .position(|x| *x == read)
            .unwrap_or_else(|| {
                self.args.push(read);
                self.args.len() - 1
            });
        self.slots[dst] = Some(slot);
    }

    fn collect(f: &Function, masks: &mut [u32]) -> Option<Self> {
        let arity = f.params.len();
        let raw = |id: usize| id < arity && f.params[id].1 == Ty::U32;
        if raw(f.result) {
            return None;
        }
        let mut boundary = Self {
            args: Vec::new(),
            slots: vec![None; arity + f.body.len()],
        };
        for (i, (_, ty)) in f.params.iter().enumerate() {
            if *ty == Ty::Bool {
                masks[i] = 1;
                boundary.observe(i, Read::Bool(i));
            }
        }
        for (k, gate) in f.body.iter().enumerate() {
            match *gate {
                Inst::Binary(Op::And, x, y) if raw(x) || raw(y) => {
                    let (input, other, left) = if raw(x) { (x, y, false) } else { (y, x, true) };
                    let Inst::Word(m) = *f.body.get(other.checked_sub(arity)?)? else {
                        return None;
                    };
                    masks[input] |= m;
                    boundary.observe(arity + k, Read::Mask(input, m, left));
                }
                Inst::Binary(_, x, y) if raw(x) || raw(y) => return None,
                Inst::Select(c, y, n) if raw(c) || raw(y) || raw(n) => return None,
                Inst::Call(..) => return None,
                _ => {}
            }
        }
        Some(boundary)
    }

    fn emit(
        &self,
        text: &mut String,
        f: &Function,
        name: &str,
        domain: &Domain,
        vars: &str,
    ) -> Result<(), String> {
        let _ = write!(text, "def {name}Circuit");
        if !self.args.is_empty() {
            let _ = write!(text, " (");
            for i in 0..self.args.len() {
                let _ = write!(text, "_x{i} ");
            }
            let _ = write!(text, ": W)");
        }
        let _ = writeln!(text, " : W :=");
        for (id, &obs) in self.slots.iter().enumerate() {
            if let Some(k) = obs {
                let _ = writeln!(text, "  let _v{id} : W := _x{k}");
            } else if let Some(k) = id.checked_sub(f.params.len()) {
                let _ = write!(text, "  let _v{id} : W := ");
                match f.body[k] {
                    Inst::Word(x) => writeln!(text, "{x}"),
                    Inst::Bit(b) => writeln!(text, "bit {b}"),
                    Inst::Binary(op, x, y) => writeln!(text, "Op.{}.eval _v{x} _v{y}", op_name(op)),
                    Inst::Select(c, y, n) => writeln!(text, "if _v{c} = 1 then _v{y} else _v{n}"),
                    Inst::Call(..) => return Err("unresolved call in finite law".into()),
                }
                .expect("writing to String");
            }
        }
        let _ = writeln!(text, "  _v{}", f.result);

        // Prove the link on arbitrary inputs. If reflexivity gets stuck,
        // normalize the concrete register reads, leaving gate data symbolic.
        let _ = write!(
            text,
            "theorem {name}Connected (ρ : Env) : result {name} ρ = {name}Circuit"
        );
        for arg in &self.args {
            let _ = write!(text, " {}", arg.argument(true));
        }
        let _ = writeln!(
            text,
            " := by\n  first\n  | rfl\n  | simp only [result, {name}, {name}Circuit, execute, run, Sator.TruthTable.read_put,\n      Nat.reduceAdd, Nat.reduceBEq, Bool.cond_true, Bool.cond_false]"
        );
        let _ = write!(text, "def {name}Eval (");
        for i in 0..domain.masks.len() {
            let _ = write!(text, "_i{i} ");
        }
        let _ = write!(text, ": Nat) : W := {name}Circuit");
        for arg in &self.args {
            let _ = write!(text, " {}", arg.argument(false));
        }
        let _ = write!(
            text,
            "\ntheorem {name}Reduced {vars} : result {name} ρ = {name}Eval"
        );
        for (i, mask) in domain.masks.iter().enumerate() {
            let _ = write!(text, " (Sator.TruthTable.project {mask} (ρ {i})).val");
        }
        let _ = writeln!(text, " := by\n  rw [{name}Connected]");
        if self.args.is_empty() {
            let _ = writeln!(text, "  rfl");
        } else {
            let lemmas = self
                .args
                .iter()
                .map(|arg| arg.coverage(&domain.masks))
                .collect::<Vec<_>>();
            let _ = writeln!(
                text,
                "  unfold {name}Eval\n  simp only [{}]",
                lemmas.join(", ")
            );
        }
        Ok(())
    }
}

pub(super) struct Domain {
    masks: Vec<u32>,
    source: Boundary,
    fused: Boundary,
}

impl Domain {
    pub(super) fn infer(plain: &Function, fast: &Function) -> Option<Self> {
        if plain.params.is_empty()
            || plain.params.len() > MAX_BITS as usize
            || plain.params != fast.params
        {
            return None;
        }
        let mut masks = vec![0; plain.params.len()];
        let source = Boundary::collect(plain, &mut masks)?;
        let fused = Boundary::collect(fast, &mut masks)?;
        let bits = masks
            .iter()
            .map(|m| u32::BITS - m.leading_zeros())
            .sum::<u32>();
        if bits == 0 || bits > MAX_BITS {
            return None;
        }
        // Round sparse masks up to a complete interval. Width zero means
        // that the only necessary representative is the zero word.
        for mask in &mut masks {
            *mask = (1u32 << (u32::BITS - mask.leading_zeros())) - 1;
        }
        Some(Self {
            masks,
            source,
            fused,
        })
    }

    fn table(&self, text: &mut String, name: &str, test: &str, a: &str, b: &str) -> String {
        let _ = write!(text, "theorem {name} : ");
        let mut proof = name.to_owned();
        let mut indices = String::new();
        for (i, mask) in self.masks.iter().enumerate() {
            let _ = write!(indices, " i{i}");
            let _ = write!(text, "Sator.TruthTable.every (fun i{i} => ");
            proof = format!(
                "(Sator.TruthTable.complete {proof} (Sator.TruthTable.project {mask} (ρ {i})))"
            );
        }
        let _ = write!(
            text,
            "Sator.TruthTable.{test} ({a}Eval{indices}) ({b}Eval{indices})"
        );
        for mask in self.masks.iter().rev() {
            let _ = write!(text, ") {}", mask + 1);
        }
        let _ = writeln!(text, " := by decide +kernel");
        proof
    }

    /// The backend already validates typing for methods of either return
    /// type. Its preservation obligation compares words, including zero.
    pub(super) fn backend(
        &self,
        text: &mut String,
        plain: &Function,
        fast: &Function,
    ) -> Result<String, String> {
        let vars = variables(plain);
        let args = arguments(plain);
        self.source.emit(text, plain, "stOriginal", self, &vars)?;
        self.fused.emit(text, fast, "stTarget", self, &vars)?;
        let proof = self.table(text, "stTable", "same", "stOriginal", "stTarget");
        Ok(format!(
            "  exact Sator.TruthTable.equal (stOriginalReduced {args}) (stTargetReduced {args})\n    {proof}\n"
        ))
    }

    pub(super) fn law(
        &self,
        text: &mut String,
        id: usize,
        vars: &str,
        plain: &Function,
        fast: &Function,
    ) -> Result<(), String> {
        let a = format!("stSource{id}");
        let b = format!("stFused{id}");
        let args = arguments(plain);
        let signature: Vec<_> = plain
            .params
            .iter()
            .map(|(_, ty)| match ty {
                Ty::Bool => ".bit",
                Ty::U32 => ".word",
            })
            .collect();

        self.source.emit(text, plain, &a, self, vars)?;
        self.fused.emit(text, fast, &b, self, vars)?;
        for name in [&a, &b] {
            let _ = writeln!(
                text,
                "theorem {name}Typed : Sator.TruthTable.typed [{}] {name} := by rfl",
                signature.join(", ")
            );
        }

        let proof = self.table(text, &format!("stTable{id}"), "row", &a, &b);
        let _ = writeln!(text,
            "theorem stRows{id} {vars} : result {a} ρ = 1 ∧ result {a} ρ = result {b} ρ :=\n  Sator.TruthTable.transfer {a}Typed {b}Typed ({a}Reduced {args}) ({b}Reduced {args})\n    {proof}");
        let _ = writeln!(
            text,
            "theorem stLaw{id} {vars} : result {a} ρ = 1 := (stRows{id} {args}).1"
        );
        let _ = writeln!(
            text,
            "theorem stPreserved{id} {vars} : result {a} ρ = result {b} ρ := (stRows{id} {args}).2"
        );
        Ok(())
    }
}
