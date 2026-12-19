use super::*;
use crate::assembly::OPCODES;

fn one(source: &str) -> Module {
    parse(&[("test.sasm", source)]).unwrap()
}

const FACT: &str = "\
sator net 1
net fact(n:U32) -> U32
  %1,%2 = copy %0
  %3 = word 0
  %4 = eq %1 %3
  %5 = bind base()
  %6 = bind step()
  %7 = select %4 %5 %6
  %8 = apply %7 %2
  return %8
end
net base(n:U32) -> U32
  erase %0
  %1 = word 1
  return %1
end
net step(n:U32) -> U32
  %1,%2 = copy %0
  %3 = word 1
  %4 = sub %1 %3
  %5 = call fact(%4)
  %6 = mul %2 %5
  return %6
end
";

#[test]
fn recursive_function_uses_the_selected_closure_only() {
    let p = one(FACT);
    assert_eq!(p.len(), 3);
    let mut value = 1_u32;
    for n in 0..=42 {
        value = value.wrapping_mul(n.max(1));
        let (answer, stats) = p.run("fact", &[n], Limits::default()).unwrap();
        assert_eq!(value, answer);
        assert_eq!(stats.calls, 2 * n as usize + 2);
        assert_eq!(stats.copies, 2 * n as usize + 1);
        assert_eq!(stats.erasures, n as usize + 2);
        let exact = Limits {
            nodes: stats.peak_nodes,
            steps: stats.interactions,
        };
        assert_eq!((answer, stats), p.run("fact", &[n], exact).unwrap());
        assert!(p
            .run(
                "fact",
                &[n],
                Limits {
                    steps: exact.steps - 1,
                    ..exact
                }
            )
            .is_err());
        assert!(p
            .run(
                "fact",
                &[n],
                Limits {
                    nodes: exact.nodes - 1,
                    ..exact
                }
            )
            .is_err());
    }
}

#[test]
fn closure_arguments_results_copies_and_captured_order_cross_files() {
    let caller = "\
sator net 1
net run(k:Bool, c:U32, x:U32) -> U32
 %3 = call build(%0, %1)
 %4 = call twice(%3, %2)
 return %4
end";
    let fns = "\
sator net 1
net twice(f:Fn, x:U32) -> U32
 %2, %3 = copy %0
 %4 = apply %2 %1
 %5 = apply %3 %4
 return %5
end
net build(flag:Bool, addend:U32) -> Fn
 %2 = bind bump(%0,%1)
 return %2
end
net bump(flag:Bool, addend:U32, x:U32) -> U32
 %3 = word 0
 %4 = select %0 %1 %3
 %5 = add %4 %2
 return %5
end";
    let p = parse(&[("call", caller), ("lib", fns)]).unwrap();
    for (flag, expected) in [(0, 10), (1, 4)] {
        let limits = Limits {
            nodes: 32,
            steps: 100,
        };
        let (v, stats) = p.run("run", &[flag, u32::MAX - 2, 10], limits).unwrap();
        assert_eq!(v, expected);
        assert_eq!(stats.calls, 5);
        assert_eq!(stats.copies, 1);
        assert_eq!(stats.erasures, 2);
    }
    assert!(p.run("run", &[2, 4, 5], Limits::default()).is_err());
    assert!(p.run("run", &[0, 4], Limits::default()).is_err());
    assert!(p.run("twice", &[0, 1], Limits::default()).is_err());
    assert!(p.run("build", &[0, 1], Limits::default()).is_err());
    assert!(p.run("bump2", &[], Limits::default()).is_err());
}

#[test]
fn nullary_tick_transfers_a_returned_function() {
    let p = one("\
sator net 1
net entry(value:U32) -> U32
 %1 = call closed()
 %2 = apply %1 %0
 return %2
end
net closed() -> Fn
 %0 = bind id()
 return %0
end
net id(v:U32) -> U32
 return %0
end");
    let (v, stats) = p.run("entry", &[99], Limits::default()).unwrap();
    assert_eq!(v, 99);
    assert_eq!(stats.calls, 3);
    assert_eq!(stats.interactions, 4);
}

#[test]
fn active_auxiliary_reconnects_before_or_after_promotion() {
    let p = one("\
sator net 1
net entry(x:U32, flag:Bool, y:U32, z:U32) -> U32
 %4 = word 1
 %5 = add %2 %4
 %6 = select %1 %5 %3
 %7 = sub %0 %6
 return %7
end");
    for b in [0, 1] {
        let (v, stats) = p.run("entry", &[7, b, 10, 20], Limits::default()).unwrap();
        assert_eq!(v, 7_u32.wrapping_sub(if b == 1 { 11 } else { 20 }));
        assert_eq!(stats.erasures, 1);
    }
}

#[test]
fn differential_scalar_primitives_preserve_wrapping_and_booleans() {
    for &(op, name) in OPCODES {
        for ty in [Ty::U32, Ty::Bool] {
            let Ok(ret) = op.result(ty, ty) else { continue };
            let unit = format!(
                "sator net 1\nnet run(a:{ty},b:{ty}) -> {ret}\n%2={name} %0 %1\nreturn %2\nend"
            );
            let p = one(&unit);
            for a in [0, 1, 2, u32::MAX].into_iter().filter(|&x| ty.accepts(x)) {
                for b in [0, 1, 3, u32::MAX].into_iter().filter(|&x| ty.accepts(x)) {
                    let (v, stats) = p
                        .run("run", &[a, b], Limits { nodes: 4, steps: 3 })
                        .unwrap();
                    assert_eq!(v, op.eval(a, b));
                    assert_eq!(stats.interactions, 3);
                }
            }
        }
    }
}

#[test]
fn recursion_exhaustion_is_bounded_and_a_partial_answer_never_escapes() {
    let p = one("\
sator net 1
net forever(x:U32) -> U32
 %1=call forever(%0)
 return %1
end
net first() -> U32
 %0=word 42
 %1=word 1
 %2=call forever(%1)
 erase %2
 return %0
end");
    let limits = Limits {
        nodes: 3,
        steps: 10_000,
    };
    assert!(p
        .run("forever", &[7], limits)
        .unwrap_err()
        .contains("interaction limit"));
    assert!(p
        .run("first", &[], Limits { nodes: 6, ..limits })
        .unwrap_err()
        .contains("interaction limit"));
    let p = one(FACT);
    assert!(p
        .run(
            "fact",
            &[1000],
            Limits {
                nodes: 32,
                ..limits
            }
        )
        .unwrap_err()
        .contains("node limit"));
    assert_eq!(p.run("fact", &[4], Limits::default()).unwrap().0, 24);
    for limits in [
        Limits {
            steps: 0,
            nodes: 12,
        },
        Limits { steps: 5, nodes: 0 },
        Limits {
            steps: MAX_STEPS + 1,
            nodes: 12,
        },
        Limits {
            steps: 1,
            nodes: MAX_NODES + 1,
        },
    ] {
        assert!(p.run("fact", &[0], limits).is_err());
    }
}

#[test]
fn invalid_wires_types_targets_and_declarations_are_rejected() {
    for source in [
        "",
        "sator 1",
        "sator net 1",
        "sator net 1\nnet bad() -> Fn\n%0=word 3\nreturn %0\nend",
        "sator net 1\nnet bad(x:U32,x:Bool) -> U32\nreturn %0\nend",
        "sator net 1\nnet bad(x:U32) -> U32\nreturn %0",
        "sator net 1\nnet bad(x:U32) -> U32\nreturn %0\nend\n?",
        "sator net 1\nnet bad(x:U32) -> U32\nreturn %0\nend\nnet bad(x:U32) -> U32\nreturn %0\nend",
    ] {
        assert!(parse(&[("case", source)]).is_err(), "{source}");
    }
    for code in [
        "return %1",
        "%1=add %0 %0\nreturn %1",
        "%1=word 1\nreturn %1",
        "%1=copy %0\nreturn %1",
        "%1,%3=copy %0\nreturn %1",
        "%1,%2=copy %0\nerase %1\nreturn %1",
        "%1,%2=word 1\nreturn %1",
        "%1=call entry()\nreturn %1",
        "%1=call missing(%0)\nreturn %1",
        "%1=bind entry(%0)\nreturn %1",
        "%1=bind entry()\n%2=add %1 %0\nreturn %2",
        "%1=bind entry()\n%2=apply %0 %1\nreturn %2",
        "%1=bind entry()\n%2=bind entry(%1)\nreturn %0",
        "%1=word 1\n%2=word 2\n%3=select %0 %1 %2\nreturn %3",
        "%1=bit true\n%2=word 3\n%3=select %1 %0 %1\nreturn %3",
        "%1=word 4294967296\nerase %0\nreturn %1",
        "return %0   trailing",
    ] {
        let source = format!("sator net 1\nnet entry(x:U32) -> U32\n{code}\nend");
        let err = parse(&[("case", &source)]).unwrap_err();
        assert!(err.starts_with("case:"), "{err} from {code}");
    }
}

#[test]
fn recursive_tail_calls_reuse_a_bounded_graph() {
    // Each iteration chooses its next target before applying it.
    let p = one("\
sator net 1
net count(n:U32) -> U32
 %1,%2=copy %0
 %3=word 0
 %4=eq %1 %3
 %5=bind stop()
 %6=bind down()
 %7=select %4 %5 %6
 %8=apply %7 %2
 return %8
end
net stop(n:U32) -> U32
 return %0
end
net down(n:U32) -> U32
 %1=word 1
 %2=sub %0 %1
 %3=call count(%2)
 return %3
end");
    let (v, stats) = p
        .run(
            "count",
            &[10_000],
            Limits {
                nodes: 16,
                steps: 300_000,
            },
        )
        .unwrap();
    assert_eq!(v, 0);
    assert_eq!(stats.calls, 20_002);
    assert!(stats.peak_nodes <= 16);
}

#[test]
fn implicit_fanout_and_erasure_preserve_branch_calls_and_limits() {
    use Expr::*;
    let params = vec![("n".into(), Kind::Word), ("f".into(), Kind::Fn)];
    let defs = vec![
        Function {
            name: "run".into(),
            params: vec![("n".into(), Kind::Word)],
            ret: Kind::Word,
            body: vec![Bind(4, vec![]), Call(1, vec![0, 1])],
            result: 2,
        },
        Function {
            name: "count".into(),
            params: params.clone(),
            ret: Kind::Word,
            body: vec![
                Word(0),
                Binary(Op::Eq, 0, 2),
                Branch {
                    guard: 3,
                    yes: 2,
                    no: 3,
                    args: vec![0, 1],
                },
            ],
            result: 4,
        },
        Function {
            name: "stop".into(),
            params: params.clone(),
            ret: Kind::Word,
            body: vec![Word(0)],
            result: 2,
        },
        Function {
            name: "next".into(),
            params,
            ret: Kind::Word,
            body: vec![Apply(1, 0), Call(1, vec![2, 1]), Binary(Op::Add, 3, 0)],
            result: 4,
        },
        Function {
            name: "decrement".into(),
            params: vec![("n".into(), Kind::Word)],
            ret: Kind::Word,
            body: vec![Word(1), Binary(Op::Sub, 0, 1)],
            result: 2,
        },
    ];
    let program = compile(&defs).unwrap();
    let text = emit(&defs).unwrap();
    assert!(text.contains("copy %"));
    assert!(text.contains("erase %"));
    assert!(text.contains("branch %"));
    let replay = one(&text);
    for n in [0, 1, 2, 5, 34] {
        let limits = Limits {
            nodes: 500,
            steps: 2000,
        };
        let answer = program.run("run", &[n], limits).unwrap();
        assert_eq!(answer.0, n * (n + 1) / 2);
        assert_eq!(answer.1.erasures, 2);
        assert_eq!(answer, replay.run("run", &[n], limits).unwrap());
    }
    let mut bad = defs;
    bad[0].name = "unsafe\nnet malicious() -> Fn".into();
    assert!(emit(&bad).is_err());
    bad[0].name = "run".into();
    bad[0].body[0] = Expr::Apply(0, 1);
    assert!(emit(&bad).is_err());
    bad[0].body[0] = Expr::Call(99, vec![]);
    assert!(compile(&bad).is_err());
    bad[0].body[0] = Expr::Bind(4, vec![]);
    bad[2].ret = Kind::Fn;
    assert!(compile(&bad).is_err());
}

#[test]
fn branch_with_empty_environment_has_no_speculative_call() {
    let text = "\
sator net 1
net entry(c:Bool) -> U32
 %1=branch %0 stop forever()
 return %1
end
net stop() -> U32
 %0=word 8
 return %0
end
net forever() -> U32
 %0=call forever()
 return %0
end";
    let limits = Limits { nodes: 3, steps: 2 };
    let program = one(text);
    assert_eq!(program.run("entry", &[1], limits).unwrap().0, 8);
    assert!(program
        .run("entry", &[0], limits)
        .unwrap_err()
        .contains("interaction limit"));
    for invalid in [
        text.replace("c:Bool", "c:U32"),
        text.replace("stop forever()", "entry forever()"),
        text.replace("stop forever()", "stop missing()"),
        text.replace("stop forever()", "stop forever(%0)"),
    ] {
        assert!(parse(&[("case", &invalid)]).is_err());
    }
}

#[test]
fn standalone_emission_is_deterministic_and_guest_names_never_escape() {
    let text = FACT.replace("fact", "guest_name_only");
    let p = one(&text);
    let limits = Limits::default();
    let rust = p.rust("guest_name_only", limits).unwrap();
    assert_eq!(rust, p.rust("guest_name_only", limits).unwrap());
    assert_eq!(rust, one(FACT).rust("fact", limits).unwrap());
    assert!(!rust.contains("guest_name_only"));
    assert!(!rust.contains("#[cfg(test)]"));
    assert!(!rust.contains("mod tests"));
    assert!(!rust.contains("include_str!"));
    assert!(rust.contains("Rule::Bind("));
    assert!(rust.contains("Rule::Binary(ir::Op::Mul)"));
    assert!(rust.contains("fn part_0_0("));
    assert!(p.rust("missing", limits).is_err());
    let closure = one("sator net 1\nnet id(f:Fn) -> Fn\nreturn %0\nend");
    assert!(closure.rust("id", limits).is_err());
}

#[cfg(target_os = "linux")]
#[test]
fn standalone_binary_preserves_results_and_exact_budget_failures() {
    use std::{fs, process::Command, time::SystemTime};
    let path = std::env::temp_dir().join(format!(
        "sator-net-{}-{}",
        std::process::id(),
        SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir(&path).unwrap();
    let mut body = String::from(FACT);
    body.push_str(
        "net dispatch(c:Bool,n:U32) -> U32\n %2=branch %0 fact spin(%1)\n return %2\nend\n",
    );
    body.push_str("net spin(n:U32) -> U32\n %1=call spin(%0)\n return %1\nend\n");
    body.push_str("net many(x:U32) -> U32\n");
    for i in 1..=36 {
        body.push_str(&format!(" %{i}=word 1\n erase %{i}\n"));
    }
    body.push_str(" return %0\nend\nnet id(x:U32) -> U32\n return %0\nend");
    let limits = Limits {
        nodes: 64,
        steps: 400,
    };
    let p = one(&body);
    let source = p.rust("dispatch", limits).unwrap();
    assert!(source.contains("fn part_5_1("));
    let input = path.join("module.rs");
    let bin = path.join("module");
    fs::write(&input, source).unwrap();
    let status = Command::new("rustc")
        .args(["--edition", "2021", "-D", "warnings", "-O"])
        .arg(&input)
        .arg("-o")
        .arg(&bin)
        .status()
        .unwrap();
    assert!(status.success());
    for args in [
        &[1, 0][..],
        &[1, 1],
        &[1, 5],
        &[1, 12],
        &[1, 1000],
        &[0, 1],
        &[2, 1],
        &[1],
    ] {
        let expected = p.run("dispatch", args, limits);
        let result = Command::new(&bin)
            .args(args.iter().map(u32::to_string))
            .output()
            .unwrap();
        assert_eq!(result.status.success(), expected.is_ok());
        match expected {
            Ok((v, _)) => {
                assert!(result.stderr.is_empty());
                assert_eq!(result.stdout, format!("{v}\n").as_bytes());
            }
            Err(e) => {
                assert!(result.stdout.is_empty());
                assert_eq!(result.stderr, format!("{e}\n").as_bytes());
            }
        }
    }
    let invalid = Command::new(&bin).args(["1", "-1"]).output().unwrap();
    assert!(!invalid.status.success() && invalid.stdout.is_empty());
    fs::remove_file(input).unwrap();
    fs::remove_file(bin).unwrap();
    fs::remove_dir(path).unwrap();
}
