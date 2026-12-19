mod support;

use sator::kernel;
use std::process::Command;
use support::{Scratch, SATOR};

const NATURAL: &str = include_str!("../examples/natural.sator");

fn build(label: &str, src: &str) -> Scratch {
    let dir = Scratch::new(label);
    dir.file("main.sator", src);
    dir.run(SATOR, &["build", "main.sator", "-o", "app"], true);
    dir
}

#[test]
fn exact_arithmetic_across_the_word_boundary() {
    let dir = build(
        "natural-cli",
        r#"
def main(a:Nat, b:Nat, mode:U32): Nat
  if mode == 0
    return a * b + 18446744073709551616
  end
  if mode == 1
    return a - b
  end
  if mode == 2
    return a / b
  end
  if mode == 3
    return a % b
  end
  select(a >= b, max(a,b), min(a,b))
end"#,
    );
    let x = "18446744073709551616";
    let y = "340282366920938463463374607431768211457";
    for (args, value) in [
        ([x, x, "0"], "340282366920938463481821351505477763072"),
        (["1", x, "1"], "0"),
        ([x, "0001", "1"], "18446744073709551615"),
        ([y, x, "2"], x),
        ([y, x, "3"], "1"),
        ([x, y, "4"], x),
        ([y, x, "4"], y),
    ] {
        assert_eq!(
            dir.run("./app", &args, true),
            format!("{value}\n").as_bytes()
        );
    }
    for args in [
        [x, "0", "2"],
        [y, "0", "3"],
        ["-1", "1", "0"],
        ["-0", "1", "4"],
        ["1.5", "2", "1"],
        ["", "1", "1"],
    ] {
        assert!(dir.run("./app", &args, false).is_empty());
    }
}

#[test]
fn promotion_and_narrowing_are_checked_at_the_chosen_branch() {
    let dir = build(
        "natural-casts",
        r#"
kernel def main(x: Nat, y: I64, m: U32): Nat
  if m == 1
    return Nat(I32(x))
  end
  if m == 2
    return Nat(U32(x))
  end
  if m == 3
    return Nat(I64(x))
  end
  return select(m == 4, Nat(U64(x)), Nat(y))
end"#,
    );
    for (i, top) in [
        i32::MAX as u128,
        u32::MAX as u128,
        i64::MAX as u128,
        u64::MAX as u128,
    ]
    .into_iter()
    .enumerate()
    {
        let mode = (i + 1).to_string();
        assert_eq!(
            dir.run("./app", &[&top.to_string(), "-1", &mode], true),
            format!("{top}\n").as_bytes()
        );
        assert!(dir
            .run("./app", &[&(top + 1).to_string(), "2", &mode], false)
            .is_empty());
    }
    assert_eq!(dir.run("./app", &["0", "42", "0"], true), b"42\n");
    assert!(dir.run("./app", &["0", "-1", "0"], false).is_empty());
}

#[test]
fn natural_captures_tuples_mutable_vectors_and_nested_recursion() {
    let dir = build(
        "natural-parallel",
        r#"
def tree(n:U32, v:Nat): Nat
  if n == 0
    v
  else
    tree(n-1, v) + tree(n-1, v+1)
  end
end
kernel def pair(i: U32, base: Nat): Tuple(Nat,Nat)
  return pack(base+Nat(i),base)
end
kernel def bump(a:MutVec(Tuple(Nat,Nat),n), n:U32): Unit
  for i in 0...n
    p = a[i]
    a[i] = pack(p.0 + 1_nat,p.1 + p.0)
  end
end
kernel def item(i: Fin(n), a:Vec(Tuple(Nat,Nat),n), n:U32, dx:Nat): Nat
  p = a[i]
  return p.0 + p.1 + dx
end
kernel def main(n: U32, k: Nat): Nat
  a = par_map(n, pair, k)
  bump(a,n)
  step = tree(4,k)
  return par_sum(n,item,a,n,step) + k
end"#,
    );
    let k = 18446744073709551616u128;
    for n in [0u128, 1, 16387] {
        let expected = k + n * (3 * k + n + 16 * k + 32);
        for threads in ["1", "4"] {
            let output = Command::new(dir.0.join("app"))
                .args([n.to_string(), k.to_string()])
                .env("ROTAS_THREADS", threads)
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert_eq!(output.stdout, format!("{expected}\n").as_bytes());
        }
    }
}

#[test]
fn no_implicit_truncation_or_negative_naturals() {
    for bad in [
        "-1nat",
        "Nat(-1)",
        "Nat(-1 + 1)",
        "Nat(-0)",
        "Nat(1.0)",
        "Nat(true)",
        "Nat(1 << 32)",
        "n & 1",
        "n | 0",
        "n >> 1",
        "~n",
        "n + x",
        "x + n",
        "n + 1u64",
        "min(x,n)",
        "select(false, n, x)",
        "18446744073709551616u64",
    ] {
        let src = format!("def f(n:Nat,x:U32):Nat\n{bad}\nend");
        assert!(kernel::parse(&[("bad.sator", &src)]).is_err(), "{src}");
    }
    for (t, e) in [
        ("U32", "n"),
        ("I64", "n"),
        ("F64", "F64(n)"),
        ("F32", "F32(n)"),
        ("U32", "buffer(n,1)[0]"),
        ("U32", "buffer(2,1)[n]"),
    ] {
        let src = format!("def f(n:Nat):{t}\n{e}\nend");
        assert!(kernel::parse(&[("bad.sator", &src)]).is_err(), "{src}");
    }
    let a = kernel::parse(&[("array.sator", "def main():Array(Nat)\nbuffer(2,0)\nend")]).unwrap();
    assert!(a.rust("main").is_err());
}

#[test]
fn natural_and_word_induction_generate_distinct_rules() {
    let word = include_str!("../examples/induction.sator")
        .replace("odds", "modular")
        .replace("square", "modSquare")
        .replace("main", "other");
    let module = kernel::parse(&[("n.sator", NATURAL), ("w.sator", &word)]).unwrap();
    let proof = module.induction().unwrap();
    assert_eq!(proof.laws(), ["square", "modSquare"]);
    assert!(proof
        .script()
        .contains("apply Sator.NaturalInduction.verified"));
    assert!(proof.script().contains("apply verified"));
    assert!(!proof.script().contains("offset"));
    for source in [
        NATURAL.replace("n - 1, offset", "n - 2, offset"),
        NATURAL.replace("n * n", "n / 1"),
        NATURAL.replace("n * n", &"9".repeat(1025)),
        NATURAL.replace("offset: Nat", "offset: U32"),
    ] {
        assert!(kernel::parse(&[("bad.sator", &source)]).is_err());
    }
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn lean_accepts_the_law_and_rejects_a_changed_successor_before_build() {
    let dir = build("natural-law", NATURAL);
    assert_eq!(
        dir.run("./app", &["18446744073709551616"], true),
        b"340282366920938463481821351505477763072\n"
    );
    let word = include_str!("../examples/induction.sator")
        .replace("odds", "modular")
        .replace("square", "modSquare")
        .replace("main", "other");
    dir.file("both.sator", &format!("{NATURAL}\n{word}"));
    dir.run(env!("CARGO_BIN_EXE_tenet"), &["prove", "both.sator"], true);
    for claim in ["n * n + offset + n", "1 + n * n + offset"] {
        dir.file("wrong.sator", &NATURAL.replace("n * n + offset", claim));
        dir.run(SATOR, &["build", "wrong.sator", "-o", "wrong"], false);
        assert!(!dir.0.join("wrong").exists());
        assert!(!dir.0.join("wrong.exe").exists());
    }
}
