//! A finite index belongs to a particular bound, including after erasure.
mod support;

use sator::kernel;
use std::process::Command;
use support::{Scratch, SATOR};

const TENET: &str = env!("CARGO_BIN_EXE_tenet");

const PAIRS: &str = r#"
def finite(n:U32, i:Fin(n)):Fin(n)
  i
end
def seal(n:U32, i:Fin(n)):Sigma(k:U32, Fin(k))
  pack(n,finite(n,i))
end
def observe(p:Sigma(bound:U32, Fin(bound))):U32
  p.0 * 100 + finite(p.0,p.1)
end
def main(n:U32, i:U32):U32
  if i < n
    p = seal(n,i)
    observe(p)
  else
    0
  end
end"#;

fn parsed(source: &str) {
    kernel::parse(&[("pairs.sator", source)]).unwrap_or_else(|e| panic!("{e}\n{source}"));
}

fn rejects(source: &str) {
    assert!(kernel::parse(&[("bad.sator", source)]).is_err(), "{source}");
}

fn build(label: &str, source: &str) -> Scratch {
    let dir = Scratch::new(label);
    dir.file("main.sator", source);
    dir.run(SATOR, &["check", "main.sator"], true);
    dir.run(SATOR, &["build", "main.sator", "-o", "app"], true);
    dir
}

#[test]
fn guarded_pairs_cross_method_boundaries_but_stay_out_of_the_cli() {
    let dir = build("pair-calls", PAIRS);
    for (args, expected) in [
        (["7", "6"], "706\n"),
        (["1", "0"], "100\n"),
        (["0", "0"], "0\n"),
        (["7", "7"], "0\n"),
        (["7", "4294967295"], "0\n"),
    ] {
        assert_eq!(dir.run("./app", &args, true), expected.as_bytes());
    }
    for entry in ["seal", "observe"] {
        dir.run(
            SATOR,
            &["build", "main.sator", "--entry", entry, "-o", "bad"],
            false,
        );
        assert!(!dir.0.join("bad").exists() && !dir.0.join("bad.exe").exists());
    }
    rejects(&PAIRS.replace("i < n", "i <= n"));
    rejects(&PAIRS.replace("pack(n,finite(n,i))", "pack(n,n)"));
    rejects(&PAIRS.replace("seal(n,i)", "seal(i,n)"));
    rejects(&PAIRS.replace(
        "n:U32, i:Fin(n)):Fin(n)\n  i",
        "n:U32, i:Fin(n)):Fin(n)\n  n",
    ));
}

#[test]
fn one_projection_cannot_certify_another_package() {
    let source = r#"
kernel def accept(n:U32, i:Fin(n)):U32
  return i
end
kernel def join(p:Sigma(n:U32,Fin(n)), q:Sigma(n:U32,Fin(n))):U32
  return accept(p.0,p.1) + accept(q.0,q.1)
end"#;
    parsed(source);
    for change in ["q.0,p.1", "p.0,q.1", "p.1,p.0", "p.0,p.0"] {
        rejects(&source.replace("p.0,p.1", change));
    }
    rejects(&source.replace("p:Sigma(n:U32,Fin(n))", "p:Tuple(U32,U32)"));
    rejects(&PAIRS.replace("Sigma(k:U32, Fin(k))", "Tuple(U32,U32)"));
    for mutation in ["p = q", "p = pack(1,1)", "swap(p,q)"] {
        rejects(&source.replace("return accept", &format!("{mutation}\n  return accept")));
    }
    let local = PAIRS.replace("observe(p)", "finite(p.0,p.1)");
    parsed(&local);
    rejects(&local.replace("p = seal(n,i)", "p = seal(n,i)\n    p = pack(0,0)"));
    rejects(&PAIRS.replace("p = seal(n,i)", "p = pack(i,n)"));

    let calls = format!(
        "{PAIRS}\ndef both(n:U32,m:U32,i:Fin(n),j:Fin(m)):U32
  left = seal(n,i)
  right = seal(m,j)
  finite(left.0,left.1) + finite(right.0,right.1)
end"
    );
    parsed(&calls);
    rejects(&calls.replace("left.0,left.1", "left.0,right.1"));
}

#[test]
fn only_an_inhabited_local_family_can_be_packed() {
    let source = "kernel def main(m:U32):Sigma(n:U32,Fin(n))\n return pack(1,0)\nend";
    parsed(source);
    for value in [
        "pack(0,0)",
        "pack(0,1)",
        "pack(9,9)",
        "pack(m,m)",
        "pack(m,0)",
    ] {
        rejects(&source.replace("pack(1,0)", value));
    }
    for family in [
        "Sigma(n:U32,Fin(m))",
        "Sigma(n:U32,Fin(missing))",
        "Sigma(n:U64,Fin(n))",
        "Sigma(n:U32,Fin(0))",
        "Sigma(n:U32,U32)",
    ] {
        rejects(&source.replace("Sigma(n:U32,Fin(n))", family));
    }
    rejects(&source.replace("pack(1,0)", "pack(n,0)"));
}

fn access(body: &str) -> String {
    format!("kernel def read(n:U32,i:U32,j:U32,a:Vec(U32,n)):U32\n{body}\nend")
}

#[test]
fn comparison_orientation_and_boolean_polarity_are_significant() {
    for (guard, yes, no) in [
        ("i < n", "a[i]", "0"),
        ("n > i", "a[i]", "0"),
        ("i >= n", "0", "a[i]"),
        ("n <= i", "0", "a[i]"),
        ("!(i >= n)", "a[i]", "0"),
        ("i < n && j < n", "a[i] + a[j]", "0"),
        ("i >= n || j >= n", "0", "a[i] + a[j]"),
    ] {
        let branch = |left, right| {
            access(&format!(
                "if {guard}\n return {left}\nelse\n return {right}\nend"
            ))
        };
        parsed(&branch(yes, no));
        rejects(&branch(no, yes));
    }
    for guard in ["i <= n", "n >= i", "i != n", "j < n", "i < n || j < n"] {
        rejects(&access(&format!("if {guard}\n return a[i]\nend\nreturn 0")));
    }
    rejects(&access(
        "if i >= n && j >= n\n return 0\nelse\n return a[i]\nend",
    ));
}

#[test]
fn short_circuit_and_lazy_selection_do_not_visit_an_invalid_index() {
    let source = r#"
kernel def probe(a:Vec(U32,n), n:U32, i:U32):U32
  yes = i < n && a[i] == 17
  no = i >= n || a[i] == 0
  x = select(i < n, a[i], 3)
  y = select(i >= n, 5, a[i])
  return x + y + select(yes, 100, 0) + select(no, 1, 0)
end
kernel def main(n:U32, i:U32):U32
  a = buffer(n,17)
  return probe(a,n,i)
end"#;
    let dir = build("pair-lazy", source);
    for (args, expected) in [
        (["2", "1"], "134\n"),
        (["2", "2"], "9\n"),
        (["0", "0"], "9\n"),
        (["1", "4294967295"], "9\n"),
    ] {
        assert_eq!(dir.run("./app", &args, true), expected.as_bytes());
    }
    for (before, after) in [
        ("i < n &&", "i < n ||"),
        ("i >= n ||", "i >= n &&"),
        ("a[i], 3", "3, a[i]"),
        ("5, a[i]", "a[i], 5"),
    ] {
        rejects(&source.replace(before, after));
    }
}

#[test]
fn guards_stay_local_to_the_branch_and_require_stable_values() {
    parsed(&access("while i < n\n return a[i]\nend\nreturn 0"));
    for body in [
        "if i < n\n x = a[i]\nend\nreturn a[i]",
        "if i < n\n x = a[i]\nelse\n x = a[i]\nend\nreturn 0",
        "while i < n\n break\nend\nreturn a[i]",
        "if i < n\n i = n\n return a[i]\nend\nreturn 0",
        "if i < n\n swap(i,j)\n return a[i]\nend\nreturn 0",
        "while i < n\n x = a[i]\n i = i + 1\nend\nreturn 0",
        "n = n + 1\nif i < n\n return a[i]\nend\nreturn 0",
        "if i < n\n x = a[i]\nend\nif j < n\n x = a[i]\nend\nreturn 0",
        "if i < n\n k = i\n x = a[k]\nelse\n k = j\n x = a[k]\nend\nreturn 0",
    ] {
        rejects(&access(body));
    }
}

#[test]
fn rebinding_cannot_silently_remove_a_vector_index_obligation() {
    let method = |body: &str| {
        format!(
            "kernel def make(n:U32):Vec(U32,n)
  return buffer(n,17)
end
kernel def main(n:U32,i:U32):U32
  {body}
end"
        )
    };
    for body in [
        "v = make(n)\nreturn v[n]",
        "v = make(n)\nv = make(n)\nreturn v[n]",
        "v = buffer(n,0)\nv = make(n)\nreturn v[n]",
        "v = make(n)\nw = make(n)\nswap(v,w)\nreturn v[n]",
        "v = make(n)\nif i < n\n return v[n]\nend\nv = make(n)\nreturn 0",
    ] {
        rejects(&method(body));
    }

    // Reusing a name in a sibling branch creates a distinct binding.
    let separate = method(
        "if i >= n
    v = buffer(n,0)
    v = buffer(n,1)
    return len(v)
  else
    v = make(n)
    return v[i]
  end",
    );
    parsed(&separate);
    rejects(&separate.replace("v[i]", "v[n]"));
}

#[test]
fn a_saved_index_survives_a_write_but_a_second_load_does_not() {
    let source = r#"
kernel def read(n:U32, slot:MutVec(U32,1), a:Vec(U32,n)):U32
  i = slot[0]
  if i < n
    slot[0] = n
    return a[i]
  end
  return 0
end"#;
    parsed(source);
    rejects(
        &source
            .replace("i < n", "slot[0] < n")
            .replace("a[i]", "a[slot[0]]"),
    );
}

#[test]
fn modulo_and_loop_indices_preserve_vector_output_and_reject_zero_divisors() {
    let source = r#"
kernel def wrap(x:U32, n:U32):Fin(n)
  return x % n
end
kernel def fill(a:MutVec(U32,n), n:U32, x:U32):Unit
  for i in 0...n
    a[i] = i + 10
  end
  a[wrap(x,n)] = 77
end
kernel def main(n:U32, x:U32):Vec(U32,n)
  a = buffer(n,0)
  fill(a,n,x)
  return a
end"#;
    let dir = build("pair-modulo", source);
    for n in [1u32, 7, 29] {
        for x in [0u32, n - 1, n, u32::MAX] {
            let mut words = (10..10 + n).collect::<Vec<_>>();
            words[(x % n) as usize] = 77;
            let bytes: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
            assert_eq!(
                dir.run("./app", &["--raw", &n.to_string(), &x.to_string()], true),
                bytes
            );
        }
    }
    assert!(dir.run("./app", &["--raw", "0", "9"], false).is_empty());
    // Observe the failed remainder directly, independently of array bounds.
    dir.run(
        SATOR,
        &["build", "main.sator", "--entry", "wrap", "-o", "modulo"],
        true,
    );
    assert_eq!(dir.run("./modulo", &["9", "7"], true), b"2\n");
    assert!(dir.run("./modulo", &["9", "0"], false).is_empty());
    rejects(&source.replace("x % n", "x % (n + 1)"));
    rejects(&source.replace("0...n", "0...n + 1"));
}

#[test]
#[ignore = "requires Lean 4.36.0"]
fn tenet_checks_the_pair_program_and_rejects_a_changed_witness() {
    let dir = Scratch::new("pair-proof");
    dir.file("main.sator", PAIRS);
    dir.run(TENET, &["prove", "main.sator"], true);
    let script = String::from_utf8(dir.run(TENET, &["lean", "main.sator"], true)).unwrap();
    let review = |source: &str| {
        dir.file("Review.lean", source);
        Command::new(std::env::var_os("SATOR_LEAN").unwrap_or_else(|| "lean".into()))
            .current_dir(&dir.0)
            .env("ELAN_TOOLCHAIN", "leanprover/lean4:v4.36.0")
            .args(["-DwarningAsError=true", "Review.lean"])
            .output()
            .unwrap()
    };
    let clean = review(&script);
    assert!(
        clean.status.success(),
        "{}{}",
        String::from_utf8_lossy(&clean.stdout),
        String::from_utf8_lossy(&clean.stderr)
    );

    // Keep the original assumptions and proof, changing just the index
    // in the generated conclusion from an inhabitant to its exclusive bound.
    let conclusion = script
        .lines()
        .filter(|line| line.starts_with("theorem dependent"))
        .find_map(|line| line.rsplit_once(" : ")?.1.strip_prefix("Packed "))
        .expect("pair obligation");
    let (bound, index) = conclusion
        .strip_suffix(" :=")
        .unwrap()
        .split_once(' ')
        .unwrap();
    assert_ne!(bound, index);
    let changed = script.replacen(
        &format!(" : Packed {conclusion}"),
        &format!(" : Packed {bound} {bound} :="),
        1,
    );
    let bad = review(&changed);
    assert_eq!(bad.status.code(), Some(1));
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&bad.stdout),
        String::from_utf8_lossy(&bad.stderr)
    );
    assert!(log.contains("error") && log.contains("mismatch"), "{log}");

    dir.file(
        "bad.sator",
        &PAIRS.replace("pack(n,finite(n,i))", "pack(n,n)"),
    );
    dir.run(TENET, &["prove", "bad.sator"], false);
    dir.run(TENET, &["lean", "bad.sator", "-o", "bad.lean"], false);
    assert!(!dir.0.join("bad.lean").exists());
}
