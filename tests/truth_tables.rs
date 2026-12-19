//! Finite laws over masked words and Boolean arguments in 32-bit ABI slots.
use sator::{hir, mir, prove, service};

const RIPPLE: &str = concat!(
    include_str!("../examples/adder/ripple.sator"),
    "\n",
    include_str!("../examples/adder/spec.sator")
);

const MIXED: &str = r#"law same(x : U4)
  x == x
end
law xor_cancel(x : U5, y : U4)
  (x ^ U5(y)) ^ U5(y) == x
end
law left(x : U32)
  (5 & x) == (x & 5)
end
law bools(x : Bool, y : Bool)
  (x ^ y) == (x != y)
end
law mixed(x : Bool, y : U4, z : U4)
  a = if x
    y
  else
    z
  end
  (a == y) | (a == z)
end
law unused(x : U32, y : U3)
  (y + 1) - 1 == y
end
law wide(x : U32)
  x + 0 == x
end
"#;

fn obligations(src: &str) -> prove::Obligations {
    let p = hir::parse(&[("wires.sator", src)]).unwrap();
    prove::obligations(&p).unwrap()
}

const WEIGHT_LIMIT: &str = r#"law reject_overweight(rush: Bool)
  quote(100, 10, 90, 303, 122, 76, 5001, 4, rush) == 0
end
"#;

const SURCHARGE: &str = r#"law surcharge(rush: Bool, booked: Bool, priority: Bool)
  premium = rush & booked & priority
  expected = if premium
    21884
  else
    21484
  end
  quote(100, 10, 90, 303, 122, 76, 5000, 4, premium) == expected
end
"#;

fn fleet(laws: &str) -> service::Service {
    let (defs, _) = include_str!("../examples/fleet/fleet.sator")
        .split_once("law no_motion")
        .unwrap();
    service::compile(&[("fleet.sator", &format!("{defs}{laws}"))]).unwrap()
}

fn broken() -> String {
    RIPPLE.replace("(a3 & b3) | (p3 & c2)", "(a3 & b3) & (p3 & c2)")
}

#[test]
fn all_rows_and_arbitrary_high_bits() {
    let p = hir::parse(&[("wires.sator", RIPPLE)]).unwrap();
    let proof = prove::obligations(&p).unwrap();
    assert!(proof.script().contains(") 2) 16) 16 := by decide +kernel"));
    assert!(proof
        .script()
        .contains("Sator.TruthTable.read 15 8 (ρ 0) rfl"));
    assert!(proof.script().contains("theorem stSource0Connected"));
    assert!(proof.script().contains("theorem stFused0Typed"));
    for optimize in [false, true] {
        let f = mir::lower(&p, &p.functions[0], optimize).unwrap();
        let net = mir::Net::compile(&f).unwrap();
        for i in 0..512_u32 {
            let (x, y, c) = (i & 15, (i >> 4) & 15, i >> 8);
            for row in [[x, y, c], [x | !15, y | 0xaaaa_aaa0, c | !1]] {
                assert_eq!(net.reduce(&row).unwrap(), x + y + c);
            }
        }
    }
    let src = broken();
    let p = hir::parse(&[("broken.sator", &src)]).unwrap();
    for optimize in [false, true] {
        let f = mir::lower(&p, &p.laws[0], optimize).unwrap();
        assert_eq!(mir::reduce(&f, &[8, 8, 0]).unwrap(), 0);
    }
}

#[test]
fn boolean_guards_cover_every_input_of_both_schedules() {
    let svc = fleet(&format!("{WEIGHT_LIMIT}{SURCHARGE}"));
    let program = svc.program();
    let proof = prove::obligations(program).unwrap();
    assert_eq!(proof.script().matches("theorem stTable").count(), 2);
    assert!(proof.script().contains(") 2) 2) 2 := by decide +kernel"));

    // Changing only the premium fee makes the last of eight rows false.
    let bad = fleet(&SURCHARGE.replace("21884", "21885"));
    for optimize in [false, true] {
        let weight = mir::lower(program, &program.laws[0], optimize).unwrap();
        let valid = mir::lower(program, &program.laws[1], optimize).unwrap();
        let altered = mir::lower(bad.program(), &bad.program().laws[0], optimize).unwrap();
        for i in 0..8_u32 {
            let row = [i & 1, (i >> 1) & 1, i >> 2];
            assert_eq!(mir::reduce(&weight, &row[..1]).unwrap(), 1);
            assert_eq!(mir::reduce(&valid, &row).unwrap(), 1);
            assert_eq!(mir::reduce(&altered, &row).unwrap(), u32::from(i != 7));
        }
    }
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn kernel_checks_boolean_service_guards_and_rejects_changed_rows() {
    let valid = fleet(&format!("{WEIGHT_LIMIT}{SURCHARGE}"));
    prove::obligations(valid.program())
        .unwrap()
        .verify()
        .unwrap();
    for law in [
        WEIGHT_LIMIT.replace("5001", "5000"),
        SURCHARGE.replace("21884", "21885"),
    ] {
        let bad = fleet(&law);
        let failure = prove::obligations(bad.program())
            .unwrap()
            .verify()
            .unwrap_err();
        assert!(
            failure.contains("TruthTable.row") && failure.contains("is false"),
            "{failure}"
        );
    }
}

#[test]
fn rejects_large_or_incomplete_projections() {
    for src in [
        "law large(x:U5,y:U5)\nx + y == y + x\nend",
        "law full(x:U32)\nx + 0 == x\nend",
        "law escaped(x:U32)\n(x & 7) == x\nend",
        "law branch(c:Bool,x:U32)\na = if c\nx\nelse\n0\nend\na == 0\nend",
        "law high_bit(x:U32)\n(x & 2147483648) == 0\nend",
    ] {
        let p = obligations(src);
        assert!(!p.script().contains("TruthTable"));
        assert!(p.script().contains("grind"));
    }
    let mixed = obligations(MIXED);
    assert_eq!(mixed.script().matches("theorem stTable").count(), 6);
    assert!(mixed.script().contains("Sator.TruthTable.read_left 7 5"));
    assert!(mixed.script().contains("theorem stPreserved6"));
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn kernel_accepts_valid_laws_and_rejects_a_broken_carry() {
    obligations(RIPPLE).verify().unwrap();
    obligations(MIXED).verify().unwrap();
    let failure = obligations(&broken()).verify().unwrap_err();
    assert!(
        failure.contains("Tactic `decide` proved that the proposition"),
        "{failure}"
    );
    assert!(failure.contains("is false"), "{failure}");
    // The union of observations includes bit three even if an earlier
    // observation only uses bit zero. Raw input 8 must remain reachable.
    let masked = obligations("law altered(x:U32)\n(x & 1) == (x & 9)\nend");
    assert!(masked.script().contains("Sator.TruthTable.read 15 9"));
    let failure = masked.verify().unwrap_err();
    assert!(
        failure.contains("TruthTable.row") && failure.contains("is false"),
        "{failure}"
    );
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn certificate_compares_words_and_rejects_a_different_implementation() {
    let p = hir::parse(&[("wires.sator", RIPPLE)]).unwrap();
    let f = mir::lower(&p, &p.functions[0], true).unwrap();
    let checked = prove::backends(&p, &f).unwrap();
    assert!(checked.proof.script().contains("Sator.TruthTable.same"));
    checked.proof.verify().unwrap();

    // Keep the exact same method signature, with one wrong carry gate.
    // Each artifact matches its generator. Preservation must still fail.
    let src = broken();
    let q = hir::parse(&[("broken.sator", &src)]).unwrap();
    let g = mir::lower(&q, &q.functions[0], true).unwrap();
    let wrong = prove::backends(&p, &g).unwrap();
    let failure = wrong.proof.verify().unwrap_err();
    assert!(failure.contains("TruthTable.same"), "{failure}");
    assert!(failure.contains("is false"), "{failure}");
}
