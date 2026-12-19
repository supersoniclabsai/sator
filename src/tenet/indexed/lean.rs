use super::*;
use std::fmt::Write;

fn col(c: Cell) -> String {
    format!("⟨{}, by decide⟩", c.column)
}

fn index(i: Index) -> String {
    match i {
        Index::Row => "i".into(),
        Index::Ptr(p) => format!("p{p}"),
    }
}

fn compare(test: Test) -> &'static str {
    match test {
        Test::Eq => "=",
        Test::Ne => "≠",
        Test::Lt => "<",
        Test::Le => "≤",
        Test::Gt => ">",
        Test::Ge => "≥",
    }
}

fn expr(e: &Expr, w: u8, source: &str) -> String {
    match e {
        Expr::Const(n) => format!("({n} : BitVec {w})"),
        Expr::Arg(a) => format!("v{a}"),
        Expr::Local(i) => format!("t{i}"),
        Expr::Cell(c, old) => {
            let at = if source == "r" {
                "r".into()
            } else {
                let m = if *old { "a" } else { source };
                format!("{m} {}", index(c.index))
            };
            format!("(BitVec.ofNat {w} ({at} {}))", col(*c))
        }
        Expr::Binary(op, a, b) => {
            let sign = match op {
                Op::Add => "+",
                Op::Sub => "-",
                Op::Mul => "*",
                Op::And => "&&&",
                Op::Or => "|||",
                Op::Xor => "^^^",
            };
            format!("({} {sign} {})", expr(a, w, source), expr(b, w, source))
        }
    }
}

fn command(cmd: &Command) -> String {
    match cmd {
        Command::Point(c, v) => format!(
            ".point {} {} (fun s => pack ({}))",
            index(c.index),
            col(*c),
            expr(v, c.width, "s")
        ),
        Command::Each(body) => {
            let mut out = String::from(".each (fun _ r =>\n");
            for a in body {
                match a {
                    Action::Bind(id, w, v) => {
                        let _ = writeln!(out, "    let t{id} := {}", expr(v, *w, "r"));
                    }
                    Action::Set(c, v) => {
                        let _ = writeln!(
                            out,
                            "    let r := patch r {} (pack ({}))",
                            col(*c),
                            expr(v, c.width, "r")
                        );
                    }
                }
            }
            out.push_str("    r)");
            out
        }
    }
}

// After identifying mutually ordered indices, give each equivalence
// class a unique rank extending the partial order. Lean must independently
// accept this concrete witness, including every strict inequality.
fn witness(p: &Procedure, ptrs: &[usize]) -> String {
    let n = p.sig.args.len();
    let mut le = vec![vec![false; n]; n];
    for &a in ptrs {
        le[a][a] = true;
    }
    for &(a, op, b) in &p.contract.pre {
        if matches!(op, Test::Eq | Test::Le | Test::Lt) {
            le[a][b] = true;
        }
        if matches!(op, Test::Eq | Test::Ge | Test::Gt) {
            le[b][a] = true;
        }
    }
    for &k in ptrs {
        for &i in ptrs {
            for &j in ptrs {
                le[i][j] |= le[i][k] && le[k][j];
            }
        }
    }
    let mut order = ptrs.to_vec();
    order.sort_by_key(|&i| {
        (
            ptrs.iter().filter(|&&a| le[a][i]).count(),
            ptrs.iter().find(|&&a| le[a][i] && le[i][a]).copied(),
        )
    });
    let mut args = ptrs.len().max(1).to_string();
    for &i in ptrs {
        let rank = order
            .iter()
            .position(|&a| le[a][i] && le[i][a])
            .expect("reflexive closure");
        let _ = write!(args, " ⟨{rank}, by decide⟩");
    }
    args
}

pub(super) fn emit(p: &Procedure) -> Obligations {
    let mut text = String::from("import Std\n");
    crate::tenet::append_module(&mut text, include_str!("../../../proof/IndexedMemory.lean"));
    text.push_str("\nopen Sator.IndexedMemory\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n");
    let mut params = String::from("(n : Nat)");
    let mut args = String::from("n");
    let mut ptrs = Vec::new();
    for (i, (_, arg)) in p.sig.args.iter().enumerate() {
        if matches!(arg, Kind::Pointer(_)) {
            ptrs.push(i);
            let _ = write!(params, " (p{i} : Fin n)");
            let _ = write!(args, " p{i}");
        }
    }
    let pre = p
        .contract
        .pre
        .iter()
        .map(|&(a, op, b)| format!("p{a} {} p{b}", compare(op)))
        .collect::<Vec<_>>()
        .join(" ∧ ");
    let pre = if pre.is_empty() { "True" } else { &pre };
    let _ = writeln!(text, "\ndef stRequires {params} : Prop := {pre}");
    let _ = writeln!(
        text,
        "theorem stFeasible : stRequires {} := by unfold stRequires; decide",
        witness(p, &ptrs)
    );
    let k = p.sig.columns;
    let allow = p
        .contract
        .writes
        .iter()
        .map(|&c| match c.index {
            Index::Row => format!("c = {}", col(c)),
            Index::Ptr(i) => format!("(i = p{i} ∧ c = {})", col(c)),
        })
        .collect::<Vec<_>>()
        .join(" ∨\n  ");
    let _ = writeln!(
        text,
        "def stWrites {params} (i : Fin n) (c : Fin {k}) : Prop :=\n  {allow}"
    );
    let indices = args.clone();
    for (i, (_, arg)) in p.sig.args.iter().enumerate() {
        if let Kind::Word(w) = arg {
            let _ = write!(params, " (v{i} : BitVec {w})");
            let _ = write!(args, " v{i}");
        }
    }
    let code = p.body.iter().map(command).collect::<Vec<_>>().join(",\n  ");
    let _ = writeln!(
        text,
        "def stCode {params} : List (Cmd n {k}) := [\n  {code}]"
    );
    let law = p
        .contract
        .post
        .iter()
        .map(|l| {
            let bind = if l.all { "∀ i : Fin n, " } else { "" };
            format!(
                "({bind}{} {} {})",
                expr(&l.lhs, l.width, "b"),
                compare(l.op),
                expr(&l.rhs, l.width, "b")
            )
        })
        .collect::<Vec<_>>()
        .join(" ∧\n  ");
    let _ = writeln!(
        text,
        "def stEnsures {params} (a b : Store n {k}) : Prop :=\n  {law}"
    );
    let _ = writeln!(
        text,
        "theorem stProgram {params} (m : Flat n {k}) (h : stRequires {indices}) :
    Keeps (stWrites {indices}) (rows m) (rows (run (stCode {args}) m)) ∧
    stEnsures {args} (rows m) (rows (run (stCode {args}) m)) := by
  rw [refines]
  unfold stRequires at h
  constructor
  · intro i c outside
    unfold stWrites at outside
    simp [model, stCode, spec, write, patch] <;> grind
  · simp [model, stCode, spec, write, patch, stEnsures] <;> grind"
    );
    let audits = [
        "Sator.IndexedMemory.eq_address",
        "Sator.IndexedMemory.refines",
        "stFeasible",
        "stProgram",
    ]
    .map(String::from)
    .to_vec();
    for name in &audits {
        let _ = writeln!(text, "#print axioms {name}");
    }
    Obligations {
        text,
        names: vec![p.name().into()],
        audits,
    }
}
