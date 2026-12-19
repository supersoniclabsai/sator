use super::*;
use crate::{hir, mir};

fn one(s: &str) -> Result<Program> {
    link(&[("x.sasm", s)])
}

#[test]
fn all_operations_preserve_ids_types_names_and_laws() {
    let mut body = vec![Inst::Word(u32::MAX), Inst::Bit(false), Inst::Bit(true)];
    for &(op, _) in OPCODES {
        body.push(Inst::Binary(op, 0, 1));
    }
    body.push(Inst::Select(3, 0, 1));
    body.push(Inst::Call(1, vec![1, 2]));
    let main = Function {
        name: "call".into(),
        params: vec![("import".into(), Ty::U32), ("select".into(), Ty::U32)],
        result: body.len() + 1,
        body,
        ret: Ty::U32,
    };
    let helper = Function {
        name: "_helper2".into(),
        params: main.params.clone(),
        body: vec![Inst::Binary(Op::Sub, 1, 0)],
        result: 2,
        ret: Ty::U32,
    };
    let law = Function {
        name: "assertion".into(),
        params: main.params.clone(),
        body: vec![Inst::Call(0, vec![1, 0]), Inst::Binary(Op::Eq, 1, 2)],
        result: 3,
        ret: Ty::Bool,
    };
    let p = Program {
        functions: vec![main, helper],
        laws: vec![law],
    };
    let text = emit(&p).unwrap();
    for &(_, op) in OPCODES {
        assert!(text.contains(&format!("= {op} ")));
    }
    assert_eq!(one(&text), Ok(p.clone()));
    let crlf = text.replace('\n', " # comentário\r\n");
    assert_eq!(one(&crlf), Ok(p.clone()));
    let roundtrip = one(&text).unwrap();
    assert_eq!(emit(&roundtrip).unwrap(), text);
    let law = mir::lower(&roundtrip, &roundtrip.laws[0], true).unwrap();
    assert_eq!(mir::reduce(&law, &[1, 2]), Ok(0));
}

const FIRST: &str = "sator 1
import plus(U32) -> U32
private helper(x:U32) -> U32
  %1 = word 3
  %2 = add %0 %1
  return %2
end
export main(x:U32) -> U32
  %1 = call plus(%0)
  %2 = call helper(%1)
  return %2
end
";

const SECOND: &str = "sator 1
export plus(value:U32) -> U32
  %1 = call helper(%0)
  return %1
end
private helper(value:U32) -> U32
  %1 = word 2
  %2 = add %0 %1
  return %2
end
";

#[test]
fn reordered_modules_preserve_private_scope_and_fuse_across_boundaries() {
    let a = ("first.sasm", FIRST);
    let b = ("second.sasm", SECOND);
    for files in [[a, b], [b, a]] {
        let p = link(&files).unwrap();
        assert_eq!(p.functions.len(), 4);
        assert!(p.function("helper").is_err());
        let text = emit(&p).unwrap();
        assert_eq!(text.matches("private $").count(), 2);
        assert!(!text.contains("export $"));
        assert_eq!(one(&text), Ok(p.clone()));
        let main = p.function("main").unwrap();
        let before = mir::lower(&p, main, false).unwrap();
        let after = mir::lower(&p, main, true).unwrap();
        assert_eq!(before.body.len(), 4);
        assert_eq!(after.body, [Inst::Word(5), Inst::Binary(Op::Add, 0, 1)]);
        for x in [0u32, 98, 0x8000_0000, u32::MAX] {
            let answer = x.wrapping_add(5);
            assert_eq!(mir::reduce(&before, &[x]), Ok(answer));
            assert_eq!(mir::reduce(&after, &[x]), Ok(answer));
        }
    }
}

#[test]
fn every_import_requires_one_matching_global_provider() {
    for (import, why) in [
        ("import plus(U32,Bool) -> U32", "signature mismatch"),
        ("import plus(Bool) -> U32", "signature mismatch"),
        ("import plus(U32) -> Bool", "signature mismatch"),
        ("import helper(U32) -> U32", "unresolved import"),
    ] {
        let file = format!("sator 1\n{import}");
        let e = link(&[("consumer", &file), ("provider", SECOND)]).unwrap_err();
        assert!(e.contains(why), "{e}");
    }
    let implicit = FIRST.replace("import plus(U32) -> U32", "");
    let e = link(&[("consumer", &implicit), ("provider", SECOND)]).unwrap_err();
    assert!(e.contains("undeclared"));
    let e = link(&[("a", SECOND), ("b", SECOND)]).unwrap_err();
    assert!(e.contains("duplicate public symbol"));
    let duplicate = FIRST.replace("private helper", "private plus");
    assert!(one(&duplicate)
        .unwrap_err()
        .contains("duplicate declaration"));
}

#[test]
fn linked_cycle_is_detected_after_relocation() {
    let a = "sator 1
import b() -> U32
export a() -> U32
  %0 = call b()
  return %0
end";
    let b = "sator 1
import a() -> U32
export b() -> U32
  %0 = call a()
  return %0
end";
    let err = link(&[("x", a), ("y", b)]).unwrap_err();
    assert!(err.contains("cycle"));
}

#[test]
fn laws_are_neither_callable_nor_preverified() {
    let law = "sator 1\nlaw claim() -> Bool\n%0 = bit false\nreturn %0\nend";
    let p = one(law).unwrap();
    assert_eq!(p.laws.len(), 1);
    assert_eq!(mir::reduce(&p.laws[0], &[]), Ok(0));
    assert!(one(&format!("{law}\nverified")).is_err());
    assert!(one(&format!(
        "{law}\nexport main() -> Bool\n%0 = call claim()\nreturn %0\nend"
    ))
    .is_err());
    assert!(one(&law.replace("Bool", "U32")).is_err());
    assert!(link(&[
        ("contract", law),
        ("object", "sator 1\nimport claim() -> Bool")
    ])
    .is_err());
    assert!(link(&[
        ("contract", law),
        ("object", &law.replace("law ", "export "))
    ])
    .is_err());
}

#[test]
fn reject_bad_records_before_execution() {
    for bad in [
        "",
        "sator 2",
        "sator 1 extra",
        "sator 1\nunknown",
        "sator 1\nexport $0() -> U32\n%0 = word 1\nreturn %0\nend",
        "sator 1\nimport $0() -> U32",
        "sator 1\nexport f(x:U32,x:U32) -> U32\nreturn %0\nend",
        "sator 1\nexport f() -> U32\n%0 = word 4294967296\nreturn %0\nend",
        "sator 1\nexport f() -> U32\n%0 = word -1\nreturn %0\nend",
        "sator 1\nexport f() -> U32\n%0 = word 1 x\nreturn %0\nend",
        "sator 1\nexport f() -> U32\n%0 = bit true\nreturn %0\nend",
        "sator 1\nexport f() -> Bool\n%0 = bit 1\nreturn %0\nend",
        "sator 1\nexport f() -> U32\n%1 = word 1\nreturn %1\nend",
        "sator 1\nexport f() -> U32\n%0 = add %0 %0\nreturn %0\nend",
        "sator 1\nexport f() -> U32\n%0 = word 0\nreturn %1\nend",
        "sator 1\nexport f() -> U32\n%0 = word 0\nreturn %0\nend x",
        "sator 1\nexport f() -> U32\n%0 = word 0\nreturn %0",
        "sator 1\nexport f() -> U32\n%0 = word 0\nend",
        "sator 1\nimport f(U32,) -> U32",
        "sator 1\nimport f(é) -> U32",
        "sator 1\nexport f() -> Bool\n%0 = bit false\nreturn %0\nend\0",
    ] {
        assert!(one(bad).is_err(), "accepted {bad:?}");
    }
    assert!(link(&[]).is_err());
    let mut budget = 3;
    assert!(parse::module("x", SECOND, &mut budget).is_err());
}

#[test]
fn source_identifiers_are_contextual_and_cannot_inject_records() {
    let mut p = hir::parse(&[(
        "unit.sator",
        "def export(return : U32) : U32\n return + 1\nend\n",
    )])
    .unwrap();
    assert_eq!(one(&emit(&p).unwrap()), Ok(p.clone()));
    p.functions[0].name = "entry\nend".into();
    assert!(emit(&p).is_err());
    p.functions[0].name = "entry".into();
    p.functions[0].params[0].0 = "x#suffix".into();
    assert!(emit(&p).is_err());
}
