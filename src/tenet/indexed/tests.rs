use super::*;

const MOVE: &str = include_str!("../../../examples/transfer.sator");
const SWEEP: &str = include_str!("../../../examples/shift.sator");
const MIX: &str = r#"checked def mark(n : U32, a : MutVec(U32, n), b : MutVec(U32, n), index : Fin(n)) : Unit
  writes a[*], b[index]
  ensures forall j in 0...n, a[j] == (old(a[j]) ^ 3)
  ensures b[index] == (old(a[index]) ^ 3)
  for row in 0...n
    a[row] = a[row] ^ 3
  end
  b[index] = a[index]
end"#;
fn read(src: &str) -> Result<Procedure> {
    parse(&[("program.sator", src)], &[])
}

#[test]
fn layouts_and_programs() {
    for case in [MOVE, SWEEP, MIX] {
        let p = read(case).unwrap();
        assert!(p.obligations().script().contains("rw [refines]"));
        assert!(p.antt().unwrap().contains("verified :"));
        assert!(p.plan(true).rust().starts_with("#![forbid(unsafe_code)]"));
    }
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn complete_contracts() {
    for src in [MOVE, SWEEP, MIX] {
        read(src).unwrap().obligations().verify().unwrap();
    }
}

fn malformed(src: &str, old: &str, new: &str, why: &str) {
    let changed = src.replacen(old, new, 1);
    assert_ne!(changed, src);
    let Err(e) = read(&changed) else {
        panic!("accepted {changed}");
    };
    assert!(e.contains(why), "{why:?} missing from {e:?}");
}

#[test]
fn check_each_store_even_if_later_restored() {
    malformed(
        MOVE,
        "xs[src].x = xs[src].x",
        "xs[src].dirty = 1\n  xs[src].dirty = 0\n  xs[src].x = xs[src].x",
        "writes set",
    );
    malformed(MOVE, "xs[src].x, xs[dst].x", "xs[src].x", "writes set");
    malformed(MOVE, "MutVec", "Vec", "MutVec");
    malformed(
        MOVE,
        "dst : Ptr(xs)",
        "dst : Ptr(dst)",
        "previously declared vector",
    );
    malformed(MIX, "Fin(n)", "Ptr(b)", "another region");
    malformed(MIX, "a[row] ^ 3", "a[index] ^ 3", "own row");
    malformed(MIX, "a[row] =", "a[row+1] =", "expected ']'");
    malformed(SWEEP, "b[*].point.x,", "a[*],", "through Vec");
    malformed(SWEEP, "b[i].point.x\n", "b[i].flags\n", "mixed word widths");
    malformed(SWEEP, "b[*].point.y", "b[*].point", "scalar field");
    malformed(
        MOVE,
        "xs : MutVec(Point, n)",
        "xs : MutVec(Point, m)",
        "expected 'n'",
    );
    malformed(MOVE, "dirty : U32", "x : U32", "duplicate field");
    malformed(MOVE, "dirty : U32", "next : Point", "earlier struct");
    malformed(MOVE, "src : Ptr(xs)", "src : U32", "Ptr or Fin");
    malformed(MIX, "a[row] ^ 3", "a[row] ^ 4294967296", "exceeds U32");
    malformed(
        MOVE,
        "xs[src].x = xs[src].x",
        "xs[src].x = old(xs[src].x)",
        "only available",
    );
    malformed(MOVE, "requires src", "requires amount", "Ptr or Fin");
    malformed(
        MOVE,
        "ensures xs[src].x",
        "ensures old(old(xs[src].x))",
        "only available",
    );
    malformed(MOVE, "checked def move", "checked def requires", "reserved");
}

#[test]
fn external_schema_and_source_require_an_exact_match() {
    let (head, tail) = MOVE.split_once("  requires").unwrap();
    let (law, steps) = tail.split_once("  xs[src].x = ").unwrap();
    let spec = format!(
        "{}  requires{law}end",
        head.replace("checked def", "contract def")
    );
    let source = format!("{head}  xs[src].x = {steps}");
    let check = |source: &str, spec: &str| {
        parse(
            &[("move.sator", source)],
            &[("spec.sator".to_string(), spec.to_string())],
        )
    };
    assert_eq!(
        read(MOVE).unwrap().obligations().script(),
        check(&source, &spec).unwrap().obligations().script()
    );
    assert!(check(MOVE, &spec).is_err());
    for changed in [
        spec.replace("dirty : U32", "dirty : U64"),
        spec.replace("dirty", "flag"),
        spec.replace("src : Ptr(xs)", "src : Fin(n)"),
        spec.replace("amount : U64", "amount : U32"),
        spec.replace("def move", "def copy"),
    ] {
        assert!(check(&source, &changed).is_err());
    }
}

#[test]
fn only_canonical_identifiers_reach_generated_code() {
    let p = read(
        &MOVE
            .replace("xs", "unsafe_column")
            .replace("move", "stProgram")
            .replace("amount", "untrusted_value"),
    )
    .unwrap();
    for code in [
        p.obligations().script().to_owned(),
        p.plan(true).rust(),
        p.antt().unwrap(),
    ] {
        assert!(!code.contains("unsafe_column") && !code.contains("untrusted_value"));
    }
    assert!(!p.plan(true).rust().contains("unsafe {"));
    assert!(p.antt().unwrap().contains("Index n"));
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn reject_aliasing_vacuity_bad_order_and_wrong_laws() {
    for src in [
        MOVE.replace("requires src != dst", ""),
        MOVE.replace(
            "requires src != dst",
            "requires src == dst\n  requires dst != src",
        ),
        MOVE.replace("xs[dst].x = xs[dst].x +", "xs[dst].x = xs[dst].x -"),
        SWEEP.replace(
            "b[i].point.y = t + a[i]",
            "b[i].point.y = b[i].point.x + a[i]",
        ),
        SWEEP.replace("old(b[i].flags)", "old(b[i].flags) + 1"),
    ] {
        let e = read(&src).unwrap().obligations().verify().unwrap_err();
        assert!(e.contains("unproved obligations"), "{e}");
    }
    let mut proof = read(MOVE).unwrap().obligations();
    proof.text = proof.text.replace(" ∨\n  (i = p3", " ∧\n  (i = p3");
    assert!(proof.verify().unwrap_err().contains("unproved obligations"));
}
