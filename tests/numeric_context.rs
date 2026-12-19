//! Exercise source routing and contextual typing through the command line.
mod support;

use std::process::Command;
use support::{Scratch, SATOR};

fn build(dir: &Scratch, source: &str) {
    dir.file("main.sator", source);
    dir.run(SATOR, &["check", "main.sator"], true);
    dir.run(SATOR, &["build", "main.sator", "-o", "app"], true);
}

fn rejected(dir: &Scratch, source: &str) {
    dir.file("bad.sator", source);
    let p = Command::new(SATOR)
        .current_dir(&dir.0)
        .args(["check", "bad.sator"])
        .output()
        .unwrap();
    assert_eq!(
        p.status.code(),
        Some(1),
        "{source}\n{}\n{}",
        String::from_utf8_lossy(&p.stdout),
        String::from_utf8_lossy(&p.stderr)
    );
    assert!(p.stdout.is_empty() && !p.stderr.is_empty(), "{source}");
}

#[test]
fn ordinary_comparisons_keep_the_scalar_precedence() {
    let dir = Scratch::new("numeric-precedence");
    let source = r#"
def main(a:Bool, b:Bool, c:Bool):Bool
  a | b == c
end"#;
    let helper = "\ndef unused():I32\n -1\nend";
    dir.file("scalar.sator", source);
    build(&dir, &format!("{source}{helper}"));
    for a in ["0", "1"] {
        for b in ["0", "1"] {
            for c in ["0", "1"] {
                let expected = dir.run(SATOR, &["run", "scalar.sator", "--", a, b, c], true);
                assert_eq!(dir.run("./app", &[a, b, c], true), expected);
            }
        }
    }
    for op in ["&", "^", "|"] {
        let body = format!("n {op} 3 == 1");
        let text = format!("def main(n:U32):Bool\n {body}\nend{helper}");
        dir.file("bits.sator", &text);
        dir.run(SATOR, &["check", "bits.sator"], true);
    }
    for chain in ["a == b == c", "a != b == c"] {
        rejected(
            &dir,
            &format!("{}{helper}", source.replace("a | b == c", chain)),
        );
    }
    let grouped = source.replace("a | b == c", "(a == b) == c");
    dir.file("grouped.sator", &format!("{grouped}{helper}"));
    dir.run(SATOR, &["check", "grouped.sator"], true);
    rejected(&dir, &format!("def main(n:U32):U32\n n >> 32\nend{helper}"));
    // Explicit kernels have their own established ordering of comparisons.
    dir.file(
        "explicit.sator",
        "kernel def main(a:Bool,b:Bool,c:Bool):Bool\n return a | b == c\nend",
    );
    assert_eq!(
        dir.run(SATOR, &["run", "explicit.sator", "--", "1", "0", "0"], true),
        b"1\n"
    );
}

#[test]
fn only_terminal_branches_supply_an_implicit_result() {
    let dir = Scratch::new("numeric-terminal");
    build(
        &dir,
        r#"
def read(a:Array(I32)):I32
  a[0]
end
def bump(a:Mut(I32)):Unit
  a[0] = a[0] + 1
end
def main(first:Bool, second:Bool):I32
  a = buffer(1,23i32)
  if first
    read(a)
  end
  if second
    bump(a)
  end
  if first
    if second
      read(a)
    else
      12
    end
  else
    read(a) + 10
  end
end"#,
    );
    for (args, answer) in [
        (["1", "1"], "24\n"),
        (["1", "0"], "12\n"),
        (["0", "1"], "34\n"),
        (["0", "0"], "33\n"),
    ] {
        assert_eq!(dir.run("./app", &args, true), answer.as_bytes());
    }
    rejected(&dir, "def main(c:Bool):I32\n if c\n  7\n end\nend");
    rejected(&dir, "kernel def main():I32\n 7\nend");

    // A discarded non-call expression can be rejected as a statement.
    // If accepted it must never turn into a hidden early return.
    dir.file(
        "discard.sator",
        "def main(c:Bool):I32\n if c\n  7\n end\n 12\nend",
    );
    let status = Command::new(SATOR)
        .current_dir(&dir.0)
        .args(["check", "discard.sator"])
        .output()
        .unwrap()
        .status;
    if status.success() {
        assert_eq!(
            dir.run(SATOR, &["run", "discard.sator", "--", "1"], true),
            b"12\n"
        );
    } else {
        assert_eq!(status.code(), Some(1));
    }
}

#[test]
fn negative_defaults_and_signed_literal_contexts() {
    let dir = Scratch::new("numeric-negative");
    build(
        &dir,
        r#"
def take(x:I32):I32
  x
end
def magnitude():I64
  abs(-2)
end
def main(mode:U32):I64
  x = -1
  if mode == 0
    I64(take(x))
  else
    if mode == 1
      select(-1 < 0, magnitude(), 99)
    else
      magnitude() + abs(-3)
    end
  end
end"#,
    );
    for (mode, answer) in [("0", "-1\n"), ("1", "2\n"), ("2", "5\n")] {
        assert_eq!(dir.run("./app", &[mode], true), answer.as_bytes());
    }
    rejected(&dir, "def main():Nat\n Nat(-1)\nend");
    rejected(&dir, "def main():I64\n x = -1\n x\nend");
    rejected(&dir, "def main():I64\n abs(-2i32)\nend");
}

#[test]
fn a_shift_count_does_not_choose_the_value_width_or_sign() {
    let dir = Scratch::new("numeric-shift");
    build(
        &dir,
        r#"
def shifted(distance:U64):I64
  -129 >> distance
end
def main(mode:U32):I64
  if mode == 0
    I64(-1 >> 1u64)
  else
    if mode == 1
      I64(I32(1 << 32u64))
    else
      if mode == 2
        shifted(70) + (1 << 47u64)
      else
        select(-(1 << 64u64) < 0, I64(I32(abs(1 << 64u64))), 99)
      end
    end
  end
end"#,
    );
    for (mode, answer) in [
        ("0", "-1\n"),
        ("1", "1\n"),
        ("2", "140737488355325\n"),
        ("3", "1\n"),
    ] {
        assert_eq!(dir.run("./app", &[mode], true), answer.as_bytes());
    }
    rejected(&dir, "def main():I32\n abs(1u64)\nend");
    rejected(&dir, "def main(n:I32):I32\n n << -1\nend");
    rejected(&dir, "def main(n:I64):I64\n n >> 1i32\nend");
}

#[test]
fn result_types_reach_both_tuple_choices() {
    let dir = Scratch::new("numeric-tuples");
    build(
        &dir,
        r#"
def pair(c:Bool):Tuple(Nat,I32)
  select(c, pack(18446744073709551616,1), pack(3,2))
end
def main(c:Bool):Nat
  p = pair(c)
  p.0 + Nat(p.1)
end"#,
    );
    assert_eq!(dir.run("./app", &["1"], true), b"18446744073709551617\n");
    assert_eq!(dir.run("./app", &["0"], true), b"5\n");
    rejected(
        &dir,
        "def f(c:Bool):Tuple(Nat,I32)\n select(c,pack(0,1),pack(0,2i64))\nend",
    );
}

#[test]
fn negative_literals_cannot_become_extents_or_indices() {
    let dir = Scratch::new("numeric-extents");
    for expr in [
        "buffer(-1,0i32)[0]",
        "buffer(1,0i32)[-1]",
        "par_sum(-1,item)",
        "par_map(-1,item)[0]",
    ] {
        rejected(
            &dir,
            &format!("def item(i:U32):I32\n I32(i)\nend\ndef main():I32\n {expr}\nend"),
        );
    }
    for range in ["-1...4", "0...-1"] {
        rejected(
            &dir,
            &format!("def main():I32\n x=0i32\n for i in {range}\n  x=x+1\n end\n x\nend"),
        );
    }
}

#[test]
fn routing_distinguishes_scalar_names_and_packed_words_from_numeric_syntax() {
    let dir = Scratch::new("numeric-routing");
    let source = r#"
def main(Nat:U32):U32
  I64 = Nat + 1
  I64
end
law I32(x:U32)
  main(x) == x + 1
end"#;
    dir.file("scalar.sator", source);
    let report = dir.run(SATOR, &["check", "scalar.sator"], true);
    assert!(String::from_utf8(report)
        .unwrap()
        .contains("laws typed = 1"));
    rejected(&dir, "def main():U32\n \"Nat\"\nend");
    build(&dir, "def main():U32\n \"#\" + U32(2i64)\nend");
    assert_eq!(dir.run("./app", &[], true), b"37\n");
}
