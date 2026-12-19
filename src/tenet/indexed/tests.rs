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

#[test]
fn a_shared_plan_controls_the_schedule_and_native_sweeps() {
    let shift = read(SWEEP).unwrap();
    let fused = shift.plan(true);
    let [Stage::Group { first, rest }] = &fused.stages[..] else {
        panic!("expected one fused sweep");
    };
    assert_eq!(rest.len(), 1);
    // Saving a local loads the field once. Reading that local is free.
    assert_eq!((plan::cost(first), plan::cost(rest[0])), (6, 3));
    let separate = shift.plan(false);
    let fused_proof = fused.obligations();
    let separate_proof = separate.obligations();
    let (source, fused_plan) = fused_proof.script().split_once("def stPlan ").unwrap();
    let (plain_source, plain_plan) = separate_proof.script().split_once("def stPlan ").unwrap();
    assert_eq!(source, plain_source);
    assert_eq!(fused_plan.matches(".group ").count(), 1);
    assert_eq!(plain_plan.matches(".group ").count(), 2);
    let code = fused.rust();
    assert_eq!(code.matches("workers.sweep(").count(), 1);
    assert!(code.contains("workers.sweep(mem, 2, 9,"));
    let plain = separate.rust();
    assert_eq!(plain.matches("workers.sweep(").count(), 2);
    for cost in [6, 3] {
        assert!(plain.contains(&format!("workers.sweep(mem, 1, {cost},")));
    }
    assert!(!read(MOVE).unwrap().plan(true).rust().contains("Workers"));
}

#[test]
fn point_assignment_separates_fused_groups_in_both_backends() {
    let source = include_str!("../../../benchmarks/checked/mixed.sator");
    let proc = read(source).unwrap();
    let plan = proc.plan(true);
    assert!(matches!(
        &plan.stages[..],
        [Stage::Group { rest: a, .. }, Stage::Point(..), Stage::Group { rest: b, .. }]
            if a.len() == 2 && b.len() == 2
    ));
    let code = plan.rust();
    let (before, after) = code.split_once("mem[_p3][0] = ").unwrap();
    assert!(before.contains("workers.sweep(mem, 3, 19,"));
    assert!(after.contains("workers.sweep(mem, 3, 18,"));
    let proof = plan.obligations();
    let (_, stages) = proof.script().split_once("def stPlan ").unwrap();
    let (before, after) = stages.split_once(".point p3 ").unwrap();
    assert_eq!(before.matches(".group ").count(), 1);
    assert_eq!(after.matches(".group ").count(), 1);
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn lean_rejects_missing_sweeps_reordered_updates_and_duplicate_columns() {
    fn rejected(proof: Obligations, tactic: &str) {
        let error = proof.verify().unwrap_err();
        assert!(error.starts_with("unproved obligations\n"), "{error}");
        assert!(error.contains(tactic), "{error}");
    }

    let shift = read(SWEEP).unwrap();
    let mut lost = shift.plan(true);
    let [Stage::Group { rest, .. }] = &mut lost.stages[..] else {
        panic!("expected one fused sweep");
    };
    assert_eq!(rest.len(), 1);
    rest.clear();
    rejected(lost.obligations(), "rfl");

    let mix = read(MIX).unwrap();
    let mut swapped = mix.plan(true);
    swapped.stages.swap(0, 1);
    rejected(swapped.obligations(), "rfl");

    // Keep each Fin value in bounds and break only the schema's coverage.
    let mut duplicate = shift.obligations();
    let column = "⟨⟨2, by decide⟩, .u64⟩";
    let start = duplicate.text.find("def stSchema ").unwrap();
    let field = start + duplicate.text[start..].find(column).unwrap();
    duplicate
        .text
        .replace_range(field..field + column.len(), "⟨⟨1, by decide⟩, .u64⟩");
    rejected(duplicate, "decide");
}

// Compile the same worker implementation that is embedded into an executable.
#[allow(dead_code)]
mod workers {
    use std::io::Write;
    type Result<T> = std::result::Result<T, &'static str>;
    include!("workers.rs");

    #[test]
    fn slot_selection_checks_the_cutoff_before_dividing_rows() {
        let pool = Workers {
            limit: 256,
            stats: false,
        };
        assert_eq!(pool.slots(0, 65_536), 1);
        assert_eq!(pool.slots(999_999, 3), 1);
        assert_eq!(pool.slots(1_000_000, 3), 2);
        assert_eq!(pool.slots(1_048_576, 65_536), 256);
        pool.sweep::<1>(&mut [], 1, 3, |_| panic!("empty sweep"))
            .unwrap();
    }

    #[test]
    fn caller_and_scoped_threads_cover_uneven_blocks_once() {
        let pool = Workers {
            limit: 4,
            stats: false,
        };
        let caller = std::thread::current().id();
        let mut rows = [[0, 0]; 101];
        pool.sweep(&mut rows, 1, 65_536, |row| {
            row[0] += 1;
            row[1] = u64::from(std::thread::current().id() == caller);
        })
        .unwrap();
        for (i, row) in rows.iter().enumerate() {
            assert_eq!(*row, [1, u64::from(i < 26)]);
        }
    }

    #[test]
    #[cfg(panic = "unwind")]
    fn failed_workers_are_all_joined_without_retrying_writes() {
        let pool = Workers {
            limit: 4,
            stats: false,
        };
        let mut rows = std::array::from_fn::<_, 100, _>(|i| [i as u64, 0]);
        let result = pool.sweep(&mut rows, 1, 60_000, |row| {
            row[1] += 1;
            // Two failing threads expose an early return on the first join.
            if matches!(row[0], 25 | 50) {
                panic!("simulated row failure");
            }
        });
        assert_eq!(result, Err("row worker failed"));
        for [i, visits] in rows {
            assert_eq!(visits, u64::from(i <= 25 || i == 50 || i >= 75));
        }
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
