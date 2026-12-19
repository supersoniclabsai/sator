//! Dimensional analysis and exact real obligations for physical theories.
//! Source names remain in diagnostics. Only generated variable indices,
//! parsed numbers and fixed logical constructors enter the Lean document.
use crate::hir::lex::{lex, Cursor, Source};
use crate::prove::Obligations;
use std::collections::{HashMap, HashSet};
use std::fmt::Write;

type Result<T> = std::result::Result<T, String>;
type Dim = [i16; 7];
const SCALAR: Dim = [0; 7];

// Coherent SI units. Entries are exponents of m, kg, s, A, K, mol, cd.
fn unit(s: &str) -> Option<Dim> {
    Some(match s {
        "one" | "rad" => SCALAR,
        "m" => [1, 0, 0, 0, 0, 0, 0],
        "kg" => [0, 1, 0, 0, 0, 0, 0],
        "s" => [0, 0, 1, 0, 0, 0, 0],
        "A" => [0, 0, 0, 1, 0, 0, 0],
        "K" => [0, 0, 0, 0, 1, 0, 0],
        "mol" => [0, 0, 0, 0, 0, 1, 0],
        "cd" => [0, 0, 0, 0, 0, 0, 1],
        "Hz" => [0, 0, -1, 0, 0, 0, 0],
        "N" => [1, 1, -2, 0, 0, 0, 0],
        "Pa" => [-1, 1, -2, 0, 0, 0, 0],
        "J" => [2, 1, -2, 0, 0, 0, 0],
        "W" => [2, 1, -3, 0, 0, 0, 0],
        "C" => [0, 0, 1, 1, 0, 0, 0],
        "V" => [2, 1, -3, -1, 0, 0, 0],
        "F" => [-2, -1, 4, 2, 0, 0, 0],
        "Ohm" => [2, 1, -3, -2, 0, 0, 0],
        "H" => [2, 1, -2, -2, 0, 0, 0],
        "T" => [0, 1, -2, -1, 0, 0, 0],
        _ => return None,
    })
}

fn combine(mut a: Dim, b: Dim, n: i16) -> Result<Dim> {
    for (x, y) in a.iter_mut().zip(b) {
        let d = i32::from(*x) + i32::from(y) * i32::from(n);
        *x = i16::try_from(d).map_err(|_| "SI dimension exponent overflow")?;
    }
    Ok(a)
}

#[derive(Clone)]
struct Expr {
    term: String,
    dim: Dim,
    literal_zero: bool,
}

impl Expr {
    fn new(term: String, dim: Dim) -> Result<Self> {
        if term.len() > 4096 {
            return Err("expanded physical expression exceeds 4096 bytes".into());
        }
        Ok(Self {
            term,
            dim,
            literal_zero: false,
        })
    }

    fn compatible(&self, other: &Self) -> Result<Dim> {
        if self.literal_zero {
            return Ok(other.dim);
        }
        if self.dim == other.dim || other.literal_zero {
            return Ok(self.dim);
        }
        Err(format!(
            "incompatible SI dimensions {:?} and {:?}",
            self.dim, other.dim
        ))
    }
}

fn number(c: &mut Cursor<'_>) -> Result<Expr> {
    let t = c.next();
    let integer = t
        .text
        .parse::<u64>()
        .map_err(|_| c.source.error(t.pos, "expected exact numeric literal"))?;
    let mut numerator = u128::from(integer);
    let mut scale = 1;
    if c.take(".") {
        let digits = c.next();
        if digits.text.len() > 12
            || digits.text.is_empty()
            || !digits.text.bytes().all(|b| b.is_ascii_digit())
        {
            return Err(c
                .source
                .error(digits.pos, "expected one to twelve fractional digits"));
        }
        scale = 10u128.pow(digits.text.len() as u32);
        numerator =
            numerator * scale + digits.text.parse::<u128>().map_err(|_| "invalid decimal")?;
    }
    let term = if scale == 1 {
        format!("({numerator} : ℝ)")
    } else {
        format!("(({numerator} : ℝ) / {scale})")
    };
    Ok(Expr {
        term,
        dim: SCALAR,
        literal_zero: numerator == 0,
    })
}

fn exponent(c: &mut Cursor<'_>) -> Result<i16> {
    let n = c.next();
    n.text
        .parse::<i16>()
        .ok()
        .filter(|n| (0..=16).contains(n))
        .ok_or_else(|| c.source.error(n.pos, "expected exponent from 0 to 16"))
}

fn dimension(c: &mut Cursor<'_>) -> Result<Dim> {
    let mut d = SCALAR;
    let mut sign = 1;
    loop {
        let t = c.name()?;
        let atom = unit(t.text)
            .ok_or_else(|| c.source.error(t.pos, format!("unknown SI unit {}", t.text)))?;
        let n = if c.take("^") { exponent(c)? } else { 1 };
        d = combine(d, atom, sign * n)?;
        if c.take("*") {
            sign = 1;
        } else if c.take("/") {
            sign = -1;
        } else {
            break;
        }
    }
    Ok(d)
}

#[derive(Default)]
struct Theory {
    vars: HashMap<String, Expr>,
    names: HashSet<String>,
    witnesses: Vec<String>,
    assumptions: Vec<String>,
    goals: Vec<(usize, String)>,
    laws: Vec<String>,
}

impl Theory {
    fn goal(&mut self, term: String) -> Result<()> {
        if self.goals.len() >= 128 {
            return Err("too many obligations in one theory".into());
        }
        self.goals.push((self.assumptions.len(), term));
        Ok(())
    }

    fn expression(&mut self, c: &mut Cursor<'_>, min: u8, depth: usize) -> Result<Expr> {
        if depth > 48 {
            return c.fail("physical expression too deeply nested");
        }
        let mut lhs = if c.take("(") {
            let x = self.expression(c, 0, depth + 1)?;
            c.require(")")?;
            x
        } else if c.take("-") {
            let x = self.expression(c, 3, depth + 1)?;
            Expr::new(format!("(-{})", x.term), x.dim)?
        } else if c.peek().text.starts_with(|x: char| x.is_ascii_digit()) {
            number(c)?
        } else {
            let t = c.name()?;
            match t.text {
                "sqrt" | "log" | "exp" => {
                    c.require("(")?;
                    let x = self.expression(c, 0, depth + 1)?;
                    c.require(")")?;
                    let mut d = x.dim;
                    if t.text == "sqrt" {
                        if d.iter().any(|x| x % 2 != 0) {
                            return c.fail("sqrt requires even dimension exponents");
                        }
                        for x in &mut d {
                            *x /= 2;
                        }
                        self.goal(format!("0 ≤ {}", x.term))?;
                        Expr::new(format!("(Real.sqrt {})", x.term), d)?
                    } else {
                        if d != SCALAR {
                            return c.fail("log and exp require dimensionless input");
                        }
                        if t.text == "log" {
                            self.goal(format!("0 < {}", x.term))?;
                            Expr::new(format!("(Real.log {})", x.term), SCALAR)?
                        } else {
                            Expr::new(format!("(Real.exp {})", x.term), SCALAR)?
                        }
                    }
                }
                _ => self
                    .vars
                    .get(t.text)
                    .cloned()
                    .ok_or_else(|| c.source.error(t.pos, "unknown physical quantity"))?,
            }
        };
        if min <= 3 && c.take("^") {
            let n = exponent(c)?;
            lhs = Expr::new(
                format!("({} ^ {n})", lhs.term),
                combine(SCALAR, lhs.dim, n)?,
            )?;
        }
        loop {
            let op = c.peek();
            let precedence = match op.text {
                "+" | "-" => 1,
                "*" | "/" => 2,
                _ => break,
            };
            if precedence < min {
                break;
            }
            c.next();
            let rhs = self.expression(c, precedence + 1, depth + 1)?;
            let (operator, d) = match op.text {
                "*" => ("*", combine(lhs.dim, rhs.dim, 1)?),
                "/" => {
                    self.goal(format!("{} ≠ 0", rhs.term))?;
                    ("/", combine(lhs.dim, rhs.dim, -1)?)
                }
                _ => (
                    if op.text == "+" { "+" } else { "-" },
                    lhs.compatible(&rhs)
                        .map_err(|e| c.source.error(op.pos, e))?,
                ),
            };
            lhs = Expr::new(format!("({} {operator} {})", lhs.term, rhs.term), d)?;
        }
        Ok(lhs)
    }

    fn relation(&mut self, c: &mut Cursor<'_>) -> Result<String> {
        let a = self.expression(c, 0, 0)?;
        let t = c.next();
        let cmp = match t.text {
            "==" => "=",
            "!=" => "≠",
            "<" => "<",
            ">" => ">",
            "<=" => "≤",
            ">=" => "≥",
            _ => {
                return Err(c
                    .source
                    .error(t.pos, "expected a physical equality or inequality"))
            }
        };
        let b = self.expression(c, 0, 0)?;
        a.compatible(&b).map_err(|e| c.source.error(t.pos, e))?;
        Ok(format!("({} {cmp} {})", a.term, b.term))
    }

    fn declare(&mut self, c: &mut Cursor<'_>) -> Result<()> {
        let kind = match c.peek().text {
            "given" | "assume" | "law" => c.next().text,
            _ => "let",
        };
        let t = c.name()?;
        if matches!(
            t.text,
            "given" | "assume" | "witness" | "physics" | "log" | "exp" | "sqrt"
        ) || !self.names.insert(t.text.to_owned())
        {
            return Err(c
                .source
                .error(t.pos, "reserved or duplicate quantity or proposition"));
        }
        if self.names.len() > 192 {
            return c.fail("too many physical declarations");
        }
        match kind {
            "given" => {
                if self.witnesses.len() >= 32
                    || !self.assumptions.is_empty()
                    || !self.goals.is_empty()
                    || self.vars.len() != self.witnesses.len()
                {
                    return c
                        .fail("place up to 32 given quantities before definitions and hypotheses");
                }
                c.require(":")?;
                let d = dimension(c)?;
                c.require("witness")?;
                let negative = c.take("-");
                let x = number(c)?;
                let v = if negative {
                    format!("(-{})", x.term)
                } else {
                    x.term
                };
                let name = format!("x{}", self.witnesses.len());
                self.witnesses.push(v);
                self.vars.insert(t.text.into(), Expr::new(name, d)?);
            }
            "assume" => {
                if !self.laws.is_empty() || self.assumptions.len() >= 32 {
                    return c.fail("place up to 32 assumptions before laws");
                }
                c.require(":")?;
                let prop = self.relation(c)?;
                self.assumptions.push(prop);
            }
            "law" => {
                c.require(":")?;
                let prop = self.relation(c)?;
                self.goal(prop)?;
                self.laws.push(t.text.into());
            }
            _ => {
                c.require("=")?;
                let v = self.expression(c, 0, 0)?;
                self.vars.insert(t.text.into(), v);
            }
        }
        c.newline()
    }

    fn emit(self) -> Result<Obligations> {
        if self.laws.is_empty() || self.witnesses.is_empty() {
            return Err("a theory needs at least one quantity and one law".into());
        }
        let mut text = String::new();
        for line in include_str!("../proof/Physics.lean")
            .lines()
            .take_while(|l| l.starts_with("import "))
        {
            let _ = writeln!(text, "{line}");
        }
        let mut audits = vec!["stConsistency".into()];
        // Domain lemmas quantify every theory variable, including irrelevant ones.
        text.push_str("set_option linter.unusedVariables false\n");
        text.push_str("macro \"st_prove\" : tactic => `(tactic|\n  first\n    | assumption\n    | rfl\n    | positivity\n    | (norm_num <;> done)\n    | ring1\n    | (gcongr <;> first | assumption | positivity | norm_num <;> done)\n    | linarith\n    | nlinarith\n    | (field_simp <;> ring1))\n");
        let params = (0..self.witnesses.len())
            .map(|i| format!("x{i}"))
            .collect::<Vec<_>>()
            .join(" ");
        let facts = if self.assumptions.is_empty() {
            "True".into()
        } else {
            self.assumptions.join(" ∧ ")
        };
        let _ = writeln!(
            text,
            "theorem stConsistency : ∃ ({params} : ℝ), {facts} := by"
        );
        let _ = writeln!(text, "  refine ⟨{}, ?_⟩", self.witnesses.join(", "));
        text.push_str("  norm_num\n#print axioms stConsistency\n");
        for (i, (prior, stmt)) in self.goals.iter().enumerate() {
            let id = format!("stFact{i}");
            // Domain obligations see exactly the assumptions in scope before
            // the expression. A denominator cannot justify its own nonzero proof.
            let _ = write!(text, "theorem {id} ({params} : ℝ)");
            for (j, prop) in self.assumptions.iter().take(*prior).enumerate() {
                let _ = write!(text, " (_h{j} : {prop})");
            }
            let _ = writeln!(text, " : {stmt} := by");
            text.push_str("  st_prove\n");
            let _ = writeln!(text, "#print axioms {id}");
            audits.push(id);
            if text.len() > 1024 * 1024 {
                return Err("physical proof expansion exceeds 1 MiB".into());
            }
        }
        Ok(Obligations {
            text,
            names: self.laws,
            audits,
        })
    }
}

pub fn obligations(file: &str, text: &str) -> Result<Obligations> {
    if text.len() > 1024 * 1024 {
        return Err("physical theory exceeds 1 MiB".into());
    }
    let source = Source { file, text };
    let tokens = lex(source, &mut 65536)?;
    let mut c = Cursor {
        source,
        tokens: &tokens,
    };
    c.skip_lines();
    c.require("physics")?;
    c.name()?;
    c.newline()?;
    let mut theory = Theory::default();
    while !c.take("end") {
        theory.declare(&mut c)?;
    }
    c.skip_lines();
    if !c.tokens.is_empty() {
        return c.fail("unexpected input after physical theory");
    }
    theory.emit()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn capacitor_dimensions() {
        let docs = obligations("test.sator", include_str!("../examples/capacitor.sator")).unwrap();
        assert_eq!(docs.laws(), &["energia"]);
        assert!(!docs.script().contains("capacitancia"));
        assert!(docs.script().contains("stConsistency"));
        let farad = unit("F").unwrap();
        assert_eq!(
            combine(farad, unit("V").unwrap(), 2).unwrap(),
            unit("J").unwrap()
        );
    }
    #[test]
    fn bad_units_and_assumptions() {
        for x in [
            "v == t",
            "log(t) > 0",
            "sqrt(t) > 0",
            "v + t == 0",
            "v == v\nassume cheat : v == v",
            "v == v\nend\nlaw injection",
        ] {
            let s=format!("physics test\ngiven v : V witness 1\ngiven t : s witness 2\nlaw invalid : {x}\nend");
            assert!(obligations("bad.sator", &s).is_err(), "{x}");
        }
    }
    #[test]
    fn log_domain_precedes_assumption() {
        let doc = obligations(
            "test.sator",
            "physics test\ngiven z : one witness 1\nassume a : log(z) == 0\nlaw goal : z == z\nend",
        )
        .unwrap();
        let d = doc
            .text
            .lines()
            .find(|s| s.starts_with("theorem stFact0 "))
            .unwrap();
        assert!(d.contains("0 < x0") && !d.contains("_h0"));
    }
}
