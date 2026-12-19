use sator::kernel;

const ODDS: &str = include_str!("../examples/induction.sator");
const COUNT: &str = "kernel def count(n: U32): U32
  law identity : count(n) == n by induction n
  if n == 0
    return 0
  else
    return count(n - 1) + 1
  end
end
";

fn parse(src: &str) -> Result<kernel::Module, String> {
    kernel::parse(&[("untrusted.sator", src)])
}

#[test]
fn generate_independent_obligations_without_user_identifiers() {
    let m = parse(&format!("{ODDS}\n{COUNT}")).unwrap();
    assert_eq!(m.induction_count(), 2);
    let proof = m.induction().unwrap();
    assert_eq!(proof.laws(), ["square", "identity"]);
    let script = proof.script();
    assert!(script.contains("#print axioms law0"));
    assert!(script.contains("#print axioms law2"));
    assert!(script.contains("Run (base0 _x1) (step0 _x1)"));
    for word in ["untrusted", "odds", "offset", "square", "identity", "sorry"] {
        assert!(!script.contains(word), "{word}");
    }
    assert!(
        parse(&format!("{ODDS}\n{}", COUNT.replace("identity", "square")))
            .unwrap_err()
            .contains("duplicate induction law")
    );
}

#[test]
fn reject_forged_induction_hypotheses() {
    for (old, new, reason) in [
        ("by induction n", "by induction offset", "first parameter"),
        ("n == 0", "n == 1", "against zero"),
        (
            "odds(n, offset) ==",
            "odds(offset, n) ==",
            "applied to its parameters",
        ),
        ("n * n + offset", "odds(n, offset)", "predecessor"),
        ("n - 1, offset", "n - 2, offset", "predecessor"),
        ("n - 1, offset", "n - 1, offset + 1", "predecessor"),
        ("return offset", "return odds(n - 1, offset)", "predecessor"),
        ("2 * n", "odds(n - 1, offset)", "predecessor"),
        ("odds(n - 1, offset)", "offset", "missing recursive call"),
        (
            "return offset",
            "offset = 0\n    return offset",
            "one return",
        ),
        ("n * n", "n / n", "multiplication"),
        ("n: U32", "n: Fin(offset)", "plain U32"),
    ] {
        let src = ODDS.replace(old, new);
        assert_ne!(src, ODDS);
        let error = parse(&src).unwrap_err();
        assert!(error.contains(reason), "{new}: {error}");
    }
}

#[test]
fn law_is_reserved_and_empty_proofs_fail() {
    let bad = parse("kernel def main(): U32\n law = 1\n return law\nend").unwrap_err();
    assert!(bad.contains("expected an identifier"), "{bad}");
    let bad = parse("kernel def main(law: U32): U32\n return law\nend").unwrap_err();
    assert!(bad.contains("expected an identifier"), "{bad}");
    let m = parse("kernel def main(): U32\n return 1\nend").unwrap();
    assert_eq!(m.induction_count(), 0);
    assert!(m.induction().is_err());
}
