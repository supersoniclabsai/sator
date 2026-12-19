use super::*;
use crate::dynamic::Limits;

fn one(source: &str) -> Result<Module> {
    parse(&[("case.sator", source)])
}

fn reject(source: &str, reason: &str) {
    let err = one(source).unwrap_err();
    assert!(
        err.starts_with("case.sator:") && err.contains(reason),
        "{err}"
    );
}

#[test]
fn recursive_net_and_emitted_assembly_agree() {
    let code = "net def fact(n : U32) : U32
    if n == 0
      1
    else
      n * fact(n - 1)
    end
    end";
    let group = [("recursive.sator", code)];
    let direct = parse(&group).unwrap();
    let text = assembly(&group).unwrap();
    assert_eq!(text, assembly(&group).unwrap());
    assert!(text.contains(" = branch "));
    let linked = dynamic::parse(&[("rec.sasm", &text)]).unwrap();
    assert_eq!(direct.len(), 3);
    let mut expected = 1u32;
    for n in 0..=50 {
        expected = expected.wrapping_mul(n.max(1));
        let result = direct.run("fact", &[n], Limits::default()).unwrap();
        assert_eq!(result.0, expected);
        assert_eq!(result, linked.run("fact", &[n], Limits::default()).unwrap());
    }
    assert!(direct
        .rust("fact", Limits::default())
        .unwrap()
        .contains("Rule::Branch("));
    assert!(super::super::parse(&group).is_err());
}

#[test]
fn mutual_calls_and_boolean_returns_work_across_files() {
    let m = parse(&[
        (
            "first.sator",
            "net def even(n:U32):Bool\nif n == 0\ntrue\nelse\nodd(n-1)\nend\nend",
        ),
        (
            "second.sator",
            "net def odd(n:U32):Bool\nif n == 0\nfalse\nelse\neven(n-1)\nend\nend",
        ),
    ])
    .unwrap();
    for n in [0, 1, 2, 15, 1000, 1001] {
        assert_eq!(m.run("odd", &[n], Limits::default()).unwrap().0, n % 2);
    }
}

#[test]
fn selected_branches_do_not_install_unbounded_calls() {
    let m = one("net def spin():U32
      spin()
    end
    net def entry(flag:Bool):U32
      if flag
        11
      else
        spin()
      end
    end
    net def eager():U32
      unused = spin()
      5
    end")
    .unwrap();
    let limits = Limits {
        steps: 500,
        nodes: 32,
    };
    assert_eq!(m.run("entry", &[1], limits).unwrap().0, 11);
    assert!(m
        .run("entry", &[0], limits)
        .unwrap_err()
        .contains("interaction limit"));
    assert!(m
        .run("eager", &[], limits)
        .unwrap_err()
        .contains("interaction limit"));
    assert_eq!(m.run("entry", &[1], limits).unwrap().0, 11);
}

#[test]
fn returned_procedures_and_nested_arms_keep_their_free_variables() {
    let code = "net def use(c:Bool, d:Bool, x:U32, y:U32):U32
      f = pick(c,d,x)
      from_y = twice(f,y)
      alias = from_y
      if c
        z = from_y + alias
        if d
          f.call(z)
        else
          x - z
        end
      else
        z = ->inc().call(from_y)
        if d
          z
        else
          pick(c,d,x).call(y)
        end
      end
    end
    net def pick(c:Bool,d:Bool,x:U32):Fn
      if c
        ->bias(d,x)
      else
        ->inc()
      end
    end
    net def twice(f:Fn,x:U32):U32
      f.call(f.call(x))
    end
    net def inc(x:U32):U32
      x + 1
    end
    net def bias(flag:Bool,x:U32,y:U32):U32
      if flag
        y + x
      else
        y - x
      end
    end";
    let m = one(code).unwrap();
    for (c, d, v) in [(0, 0, 11), (0, 1, 13), (1, 0, u32::MAX - 4), (1, 1, 35)] {
        assert_eq!(
            m.run("use", &[c, d, 3, 10], Limits::default()).unwrap().0,
            v
        );
    }
    assert!(m.run("pick", &[1, 0, 3], Limits::default()).is_err());
    assert!(m.run("twice", &[1, 0], Limits::default()).is_err());
}

#[test]
fn dynamic_groups_reject_bad_types_captures_and_names() {
    for (bad, why) in [
        ("def ordinary():U32\n1\nend", "only 'net def'"),
        ("law p()\ntrue\nend", "only 'net def'"),
        ("extern c other():U32", "only 'net def'"),
        (
            "net def f():U32\nf()\nend\nlaw p()\ntrue\nend",
            "only 'net def'",
        ),
        ("net def f():U8\n0\nend", "type must"),
        ("net def __st_arm_1():Bool\ntrue\nend", "reserved"),
        ("net def f(Fn:Bool):Bool\ntrue\nend", "reserved"),
        (
            "net def f(x:Bool,x:U32):Bool\ntrue\nend",
            "duplicate parameter",
        ),
        (
            "net def f():U32\nz = 0\nz = true\n1\nend",
            "duplicate binding",
        ),
        (
            "net def f():U32\nf()\nend\nnet def f():U32\n2\nend",
            "duplicate net",
        ),
        ("net def f():U32\nz()\nend", "unknown net"),
        ("net def f(x:Fn):U32\nx.call(false)\nend", "must be U32"),
        ("net def f(x:U32):U32\nx.call(0)\nend", "only Fn"),
        ("net def f(x:Fn):Bool\nx == x\nend", "require scalars"),
        ("net def f(x:U32):U32\nf(true)\nend", "expects U32"),
        ("net def f(x:U32):U32\nf()\nend", "expects 1"),
        ("net def f():U32\nf(4)\nend", "expects 0"),
        ("net def f(x:U32):Bool\n->f()\nend", "U32 result"),
        ("net def f(x:Bool):U32\n->f()\nend", "final U32"),
        (
            "net def f(x:Fn, y:U32):U32\n->f(x).call(y)\nend",
            "captured scalars",
        ),
        ("net def f(a:U32):U32\n->f()\nend", "must return U32"),
        ("net def f():Bool\ntrue + false\nend", "does not accept"),
        (
            "net def f():U32\nif 1\n0\nelse\n1\nend\nend",
            "condition must",
        ),
        (
            "net def f():U32\nif true\nfalse\nelse\n1\nend\nend",
            "same type",
        ),
        (
            "net def f():U32\nif true\nv = 4\nv\nelse\nv\nend\nend",
            "unknown binding",
        ),
        ("net def f():U32\n4294967296\nend", "U32 range"),
        ("net def f():U32\n1\nend\n2\n", "unexpected text"),
    ] {
        reject(bad, why);
    }
    assert!(one("").is_err());
    let deep = format!("net def f(x:U32):U32\n{}0\nend", "f(".repeat(MAX_DEPTH * 5));
    reject(&deep, "nesting limit");
}

#[test]
fn arm_parameter_budgets_count_only_distinct_outer_slots() {
    let xs = (0..16).map(|i| format!("x{i}")).collect::<Vec<_>>();
    let params = xs
        .iter()
        .map(|s| format!("{s}:U32"))
        .collect::<Vec<_>>()
        .join(",");
    let group = format!(
        "net def f({params}):U32\nif true\n{}\nelse\nx15\nend\nend",
        xs[..15].join("+")
    );
    reject(&group, "at most 15 outer values");
    let reduced = group.replace("\nx15\n", "\nx14\n");
    let m = one(&reduced).unwrap();
    assert_eq!(m.run("f", &[2; 16], Limits::default()).unwrap().0, 30);
    let alias = format!("net def f({params}):U32\na = x0\nif true\na\nelse\nx0\nend\nend");
    let methods = resolve(&[("a.sator", &alias)]).unwrap();
    assert_eq!(methods[1].params.len(), 1);
    assert_eq!(methods[2].params.len(), 1);
    reject(
        &format!("net def f({params},z:Bool):U32\n0\nend"),
        "up to 16 parameters",
    );
    reject(
        &format!("net def f({params}):U32\n->f().call(1)\nend"),
        "up to 8 captured scalars",
    );
}
