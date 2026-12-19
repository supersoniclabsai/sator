use super::*;
use crate::dynamic::{
    fork::cases::*,
    parallel::{execute, Answer},
    Limits, MAX_NODES, MAX_STEPS,
};
use std::collections::HashSet;
use std::sync::Mutex;
use std::thread::{self, ThreadId};

const MIX: &str = "net def main(depth : U32, seed : U32) : U32
  if depth == 0
    seed ^ (seed * 3266489917 + 21342413)
  else
    left = main(depth - 1, seed * 1664525 + 1013904223)
    right = main(depth - 1, seed * 22695477 + 1)
    (left - right * 17) ^ (seed * 16374431)
  end
end";

const TAIL: &str = "net def main(split : Bool, depth : U32) : U32
  if split
    count(depth, 3) - count(depth + 5, 17)
  else
    count(depth, 42)
  end
end
net def count(n : U32, acc : U32) : U32
  if n == 0
    acc
  else
    count(n - 1, acc + 13)
  end
end";

const DEPENDENT: &str = "net def main(n : U32) : U32
  x = bump(n)
  y = bump(n + 1)
  bump((x ^ y) + x)
end
net def bump(x : U32) : U32
  x + 1
end";

fn compile(src: &str) -> Module {
    crate::hir::net::parse(&[("net.sator", src)]).unwrap()
}

fn program(module: &Module) -> Plan {
    candidate(module, module.names["main"]).unwrap()
}

fn reference(depth: u32, seed: u32) -> u32 {
    if depth == 0 {
        seed ^ seed.wrapping_mul(3266489917).wrapping_add(21342413)
    } else {
        let l = reference(
            depth - 1,
            seed.wrapping_mul(1664525).wrapping_add(1013904223),
        );
        let r = reference(depth - 1, seed.wrapping_mul(22695477).wrapping_add(1));
        l.wrapping_sub(r.wrapping_mul(17)) ^ seed.wrapping_mul(16374431)
    }
}

#[test]
fn scalar_forks_agree_with_graph_values_and_exact_charges() {
    for source in [FIB, TREE, MIX, PARITY] {
        let module = compile(source);
        let plan = program(&module);
        for n in 0..=8 {
            let mut args = vec![n];
            if matches!(source, TREE | MIX) {
                args.push(u32::MAX - n);
            }
            let (v, stats) = module.run("main", &args, Limits::default()).unwrap();
            if source == MIX {
                assert_eq!(v, reference(n, args[1]));
            }
            let exact = Limits {
                steps: stats.interactions,
                ..Limits::default()
            };
            for w in [1, 2, 4, 16] {
                let got = execute(&plan, &args, exact, w).unwrap();
                assert_eq!((got.value, got.interactions), (v, stats.interactions));
                let short = Limits {
                    steps: exact.steps - 1,
                    ..exact
                };
                assert!(execute(&plan, &args, short, w)
                    .err()
                    .unwrap()
                    .contains("interaction limit"));
            }
            assert_eq!(module.run_auto("main", &args, exact).unwrap(), v);
        }
    }
}

// Observe actual thread identities inside initialization, including
// work after the initial cut. Count each installed frame exactly once.
struct Observed {
    plan: Plan,
    steps: Mutex<(HashSet<ThreadId>, usize)>,
}

impl Code for Observed {
    fn max_nodes(&self) -> usize {
        self.plan.max_nodes()
    }
    fn bool_mask(&self) -> usize {
        self.plan.bool_mask()
    }
    fn shape(&self, id: usize) -> Shape {
        self.plan.shape(id)
    }
    fn init(&self, id: usize, w: &mut [u32]) {
        let mut log = self.steps.lock().unwrap();
        log.0.insert(thread::current().id());
        log.1 += self.shape(id).cost;
        drop(log);
        self.plan.init(id, w);
    }
    fn child(&self, id: usize, site: usize, w: &[u32]) -> Query {
        self.plan.child(id, site, w)
    }
    fn finish(&self, id: usize, w: &mut [u32]) -> u32 {
        self.plan.finish(id, w)
    }
}

#[test]
fn one_input_starts_real_workers_and_never_replays_paid_work() {
    let plan = program(&compile(FIB));
    let baseline = execute(&plan, &[20], Limits::default(), 1).unwrap();
    let traced = Observed {
        plan,
        steps: Mutex::default(),
    };
    let limits = Limits {
        steps: baseline.interactions,
        ..Limits::default()
    };
    let Answer {
        value,
        workers,
        frontier,
        interactions,
    } = execute(&traced, &[20], limits, 4).unwrap();
    assert_eq!(
        (value, workers, frontier, interactions),
        (6765, 4, 16, limits.steps)
    );
    {
        let (ids, steps) = &mut *traced.steps.lock().unwrap();
        assert!(ids.contains(&thread::current().id()));
        assert_eq!(ids.len(), 4);
        assert_eq!(*steps + 1, limits.steps);
        ids.clear();
        *steps = 0;
    }
    let short = Limits {
        steps: limits.steps - 1,
        ..limits
    };
    assert!(execute(&traced, &[20], short, 4).is_err());
    assert!(traced.steps.lock().unwrap().1 < short.steps);
    let tiny = execute(&traced.plan, &[6], limits, 4).unwrap();
    assert_eq!((tiny.value, tiny.workers), (8, 1));
}

#[test]
fn private_stacks_and_input_errors_stay_bounded() {
    let p = program(&compile(SPIN));
    for workers in [1, 4] {
        for steps in [0, 1, 11] {
            let bad = Limits {
                nodes: MAX_NODES,
                steps,
            };
            assert!(execute(&p, &[0], bad, workers)
                .err()
                .unwrap()
                .contains("interaction limit"));
        }
        for nodes in [0, 1, 1024, MAX_NODES] {
            let bad = Limits {
                nodes,
                steps: MAX_STEPS,
            };
            assert!(execute(&p, &[0], bad, workers)
                .err()
                .unwrap()
                .contains("node limit"));
        }
    }
    let m = compile(
        "net def main(b:Bool):U32
  if b
    one() - two()
  else
    loop()
  end
end
net def one():U32
  1
end
net def two():U32
  2
end
net def loop():U32
  loop()
end",
    );
    for args in [&[][..], &[1, 1], &[2]] {
        let graph = m.run("main", args, Limits::default()).unwrap_err();
        assert_eq!(
            m.run_auto("main", args, Limits::default()).unwrap_err(),
            graph
        );
    }
    let (v, stats) = m.run("main", &[1], Limits::default()).unwrap();
    let p = program(&m);
    assert_eq!(v, u32::MAX);
    let fast = execute(&p, &[1], Limits::default(), 4).unwrap();
    assert_eq!((fast.value, fast.interactions), (v, stats.interactions));
    let mut nodes = 1;
    while execute(
        &p,
        &[1],
        Limits {
            nodes,
            ..Limits::default()
        },
        4,
    )
    .is_err()
    {
        nodes += 1;
        assert!(nodes <= 32);
    }
    assert_eq!(
        execute(
            &p,
            &[1],
            Limits {
                nodes,
                ..Limits::default()
            },
            1
        )
        .unwrap()
        .value,
        v
    );
    let loop_limit = Limits {
        nodes: 64,
        steps: 512,
    };
    assert!(m
        .run_auto("main", &[0], loop_limit)
        .unwrap_err()
        .contains("interaction limit"));
    assert!(m
        .run_auto(
            "main",
            &[1],
            Limits {
                nodes: MAX_NODES + 1,
                steps: 10
            }
        )
        .is_err());
    assert!(m
        .rust_auto(
            "main",
            Limits {
                nodes: 512,
                steps: MAX_STEPS + 1
            }
        )
        .is_err());
}

#[test]
fn dependent_or_higher_order_definitions_retain_the_fifo_driver() {
    let guard = "net def main(n:U32):U32
  if positive(n)
    n
  else
    0
  end
end
net def positive(n:U32):Bool
  n > 0
end";
    let nested = CHAIN.replace(
        "main(n : U32) : U32",
        "main(n : U32) : U32\n  inner(n) + inner(n + 1)\nend\nnet def inner(n : U32) : U32",
    );
    for src in [
        CHAIN,
        HIGHER,
        guard,
        DEPENDENT,
        &nested,
        "net def main(n:U32):U32\n n\nend",
    ] {
        let m = compile(src);
        assert!(candidate(&m, m.names["main"]).is_none());
        for limits in [Limits::default(), Limits { nodes: 2, steps: 0 }] {
            assert_eq!(
                m.run_auto("main", &[9], limits),
                m.run("main", &[9], limits).map(|r| r.0)
            );
            assert_eq!(m.rust_auto("main", limits), m.rust("main", limits));
        }
    }
    let extra = format!("{}\n{}", HIGHER.replace("main(", "hidden_guest_name("), FIB);
    let m = compile(&extra);
    let src = m.rust_auto("main", Limits::default()).unwrap();
    assert!(!src.contains("hidden_guest_name"));
    assert_eq!(
        src,
        compile(FIB).rust_auto("main", Limits::default()).unwrap()
    );
}

#[test]
fn only_complete_bounded_plans_enter_the_parallel_scheduler() {
    use std::fmt::Write;
    let selected = |text: &str| {
        let m = compile(text);
        candidate(&m, m.names["main"]).is_some()
    };
    for (calls, accepted) in [(16, true), (17, false)] {
        let sum = vec!["one()"; calls].join(" + ");
        let src = format!("net def main():U32\n {sum}\nend\nnet def one():U32\n 1\nend");
        assert_eq!(selected(&src), accepted);
    }
    for (size, accepted) in [(64, true), (65, false)] {
        let mut src = String::from("net def main():U32\n f1() + f1()\nend\n");
        for i in 1..size - 1 {
            writeln!(src, "net def f{i}():U32\n f{}()\nend", i + 1).unwrap();
        }
        writeln!(src, "net def f{}():U32\n 1\nend", size - 1).unwrap();
        assert_eq!(selected(&src), accepted);
    }
    // Each unused literal adds one wire and two actions, including its eraser.
    // The entry uses four actions, counting the unused parameter's eraser.
    for (a, b, accepted) in [(1023, 1022, true), (1024, 0, false), (1023, 1023, false)] {
        let mut src = String::from("net def main(n:U32):U32\n a() + b()\nend\n");
        for (name, extra) in [("a", a), ("b", b)] {
            writeln!(src, "net def {name}():U32").unwrap();
            for i in 0..extra {
                writeln!(src, " x{i} = 0").unwrap();
            }
            src.push_str(" 1\nend\n");
        }
        assert_eq!(selected(&src), accepted);
    }
}

#[test]
fn tail_chains_preserve_the_original_destination_and_exact_charge() {
    let m = compile(TAIL);
    let plan = program(&m);
    let depth = 4096;
    for split in [0, 1] {
        let args = [split, depth];
        let (value, stats) = m.run("main", &args, Limits::default()).unwrap();
        let expected = if split == 1 {
            0u32.wrapping_sub(79)
        } else {
            42 + 13 * depth
        };
        assert_eq!(value, expected);
        for nodes in [64, Limits::default().nodes] {
            let limits = Limits {
                nodes,
                steps: stats.interactions,
            };
            for workers in [1, 4] {
                let answer = execute(&plan, &args, limits, workers).unwrap();
                assert_eq!((answer.value, answer.interactions), (value, limits.steps));
                let parallel = split == 1 && workers == 4 && nodes > 64;
                assert_eq!(answer.workers, if parallel { 2 } else { 1 });
                let short = Limits {
                    steps: limits.steps - 1,
                    ..limits
                };
                assert!(execute(&plan, &args, short, workers)
                    .err()
                    .unwrap()
                    .contains("interaction limit"));
            }
        }
    }
}

#[test]
fn compiled_net_preserves_leaf_tail_and_join_at_the_local_boundary() {
    for width in [31, 32, 33] {
        let padding = |n| {
            (0..n)
                .map(|i| format!("  x{i} = {i}\n"))
                .collect::<String>()
        };
        let source = format!(
            "net def main(n : U32) : U32
  forward(n) - join(n + 7)
end
net def forward(n : U32) : U32
{}  leaf(n)
end
net def join(n : U32) : U32
  leaf(n) + 5
end
net def leaf(n : U32) : U32
{}  n + 17
end",
            padding(width - 2),
            padding(width - 3)
        );
        let m = compile(&source);
        let plan = program(&m);
        let shapes: Vec<_> = (0..plan.defs.len()).map(|id| plan.shape(id)).collect();
        assert!(shapes.iter().any(|s| s.tail && s.wires == width));
        assert!(shapes.iter().any(|s| s.calls == 0 && s.wires == width));
        assert!(shapes.iter().any(|s| s.calls == 1 && !s.tail));
        let (v, stats) = m.run("main", &[u32::MAX], Limits::default()).unwrap();
        assert_eq!(v, 0u32.wrapping_sub(12));
        // Force the root into a lane so the whole tree uses the stack.
        let exact = Limits {
            nodes: 2 * plan.max_nodes() + 32,
            steps: stats.interactions,
        };
        let got = execute(&plan, &[u32::MAX], exact, 4).unwrap();
        assert_eq!(
            (got.frontier, got.value, got.interactions),
            (1, v, exact.steps)
        );
        let short = Limits {
            steps: exact.steps - 1,
            ..exact
        };
        assert!(m
            .run_auto("main", &[u32::MAX], short)
            .unwrap_err()
            .contains("interaction limit"));
        with_native(&m.rust_auto("main", exact).unwrap(), |app| {
            let output = std::process::Command::new(app)
                .env("ROTAS_THREADS", "4")
                .env("ROTAS_NET_CPU_STATS", "1")
                .arg(u32::MAX.to_string())
                .output()
                .unwrap();
            assert!(output.status.success());
            assert_eq!(output.stdout, format!("{v}\n").as_bytes());
            assert_eq!(
                output.stderr,
                format!(
                    "recursive CPU workers=1 frontier=1 interactions={}\n",
                    exact.steps
                )
                .as_bytes()
            );
        });
    }
}

#[test]
fn native_forwarding_uses_constant_space_and_exact_credit() {
    let m = compile(TAIL);
    let plan = program(&m);
    let depth = 24_000u32;
    let limits = Limits {
        nodes: 64,
        steps: MAX_STEPS,
    };
    let exact = execute(&plan, &[1, depth], limits, 4).unwrap();
    let native = m
        .rust_auto(
            "main",
            Limits {
                steps: exact.interactions,
                ..limits
            },
        )
        .unwrap();
    with_native(&native, |app| {
        for (split, n) in [(0, depth), (1, depth), (1, depth + 1)] {
            let output = std::process::Command::new(app)
                .env("ROTAS_THREADS", "4")
                .env("ROTAS_NET_CPU_STATS", "1")
                .args([split.to_string(), n.to_string()])
                .output()
                .unwrap();
            if n > depth {
                assert!(!output.status.success() && output.stdout.is_empty());
                assert_eq!(output.stderr, b"net interaction limit exhausted\n");
                continue;
            }
            let result = execute(&plan, &[split, n], limits, 4).unwrap();
            assert!(output.status.success());
            assert_eq!(output.stdout, format!("{}\n", result.value).as_bytes());
            assert_eq!(
                output.stderr,
                format!(
                    "recursive CPU workers={} frontier={} interactions={}\n",
                    result.workers, result.frontier, result.interactions
                )
                .as_bytes()
            );
        }
    });
}

#[test]
fn strict_erased_calls_and_selector_cost_are_preserved() {
    let text = "sator net 1
net main(c:Bool) -> U32
  %1 = call first()
  %2 = call second()
  %3 = select %0 %1 %2
  return %3
end
net first() -> U32
  %0 = word 5
  return %0
end
net second() -> U32
  %0 = word 11
  return %0
end";
    let m = crate::dynamic::parse(&[("strict.sasm", text)]).unwrap();
    for flag in [0, 1] {
        let (v, stats) = m.run("main", &[flag], Limits::default()).unwrap();
        let got = execute(&program(&m), &[flag], Limits::default(), 4).unwrap();
        assert_eq!(got.value, v);
        assert_eq!(stats.interactions, 5);
        assert_eq!(got.interactions, stats.interactions);
    }
    let spin = text.replace("word 11", "call second()");
    let m = crate::dynamic::parse(&[("strict.sasm", &spin)]).unwrap();
    let short = Limits {
        nodes: 64,
        steps: 512,
    };
    assert!(m
        .run_auto("main", &[1], short)
        .unwrap_err()
        .contains("interaction limit"));
}

fn with_native(code: &str, check: impl FnOnce(&std::path::Path)) {
    use std::{fs, process::Command, time::SystemTime};
    let dir = std::env::temp_dir().join(format!(
        "sator-parallel-{}-{}",
        std::process::id(),
        SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir(&dir).unwrap();
    let src = dir.join("native.rs");
    let app = dir.join(format!("native{}", std::env::consts::EXE_SUFFIX));
    fs::write(&src, code).unwrap();
    let rustc = std::env::var_os("SATOR_RUSTC")
        .or_else(|| std::env::var_os("RUSTC"))
        .unwrap_or_else(|| "rustc".into());
    let out = Command::new(rustc)
        .args([
            "--edition=2021",
            "-O",
            "-Dwarnings",
            "-Coverflow-checks=yes",
        ])
        .arg(&src)
        .arg("-o")
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    check(&app);
    fs::remove_file(src).unwrap();
    fs::remove_file(app).unwrap();
    let symbols = dir.join("native.pdb");
    if symbols.try_exists().unwrap() {
        fs::remove_file(symbols).unwrap();
    }
    fs::remove_dir(dir).unwrap();
}

#[test]
fn dependent_calls_use_the_native_fifo_even_with_four_threads() {
    let m = compile(DEPENDENT);
    let limits = Limits::default();
    let code = m.rust_auto("main", limits).unwrap();
    assert_eq!(code, m.rust("main", limits).unwrap());
    with_native(&code, |app| {
        let result = std::process::Command::new(app)
            .env("ROTAS_THREADS", "4")
            .env("ROTAS_NET_CPU_STATS", "1")
            .arg("9")
            .output()
            .unwrap();
        assert!(result.status.success() && result.stderr.is_empty());
        assert_eq!(result.stdout, b"12\n");
    });
}

#[test]
fn native_binary_is_standalone_and_honors_the_same_limits() {
    use std::process::Command;
    let module = compile(MIX);
    let limits = Limits::default();
    let code = module.rust_auto("main", limits).unwrap();
    assert!(code.contains("pub mod parallel"));
    assert!(code.contains("impl parallel::Code for Program"));
    assert!(!code.contains("include_str!") && !code.contains("mod machine"));
    with_native(&code, |app| {
        for workers in [1, 4] {
            for (depth, seed) in [(0, 0), (3, 7), (13, u32::MAX), (16, 1)] {
                let result = Command::new(app)
                    .env("ROTAS_THREADS", workers.to_string())
                    .env("ROTAS_NET_CPU_STATS", "1")
                    .args([depth.to_string(), seed.to_string()])
                    .output()
                    .unwrap();
                let same = execute(&program(&module), &[depth, seed], limits, workers);
                match same {
                    Ok(a) => {
                        assert!(result.status.success());
                        assert_eq!(a.value, reference(depth, seed));
                        assert_eq!(result.stdout, format!("{}\n", a.value).as_bytes());
                        assert_eq!(
                            result.stderr,
                            format!(
                                "recursive CPU workers={} frontier={} interactions={}\n",
                                a.workers, a.frontier, a.interactions
                            )
                            .as_bytes()
                        );
                    }
                    Err(e) => {
                        assert_eq!(depth, 16);
                        assert!(!result.status.success() && result.stdout.is_empty());
                        assert_eq!(result.stderr, format!("{e}\n").as_bytes());
                    }
                }
            }
        }
        for invalid in ["0", "257", "x"] {
            let bad = Command::new(app)
                .env("ROTAS_THREADS", invalid)
                .args(["1", "2"])
                .output()
                .unwrap();
            assert!(!bad.status.success() && bad.stdout.is_empty());
            assert!(String::from_utf8_lossy(&bad.stderr).contains("ROTAS_THREADS"));
        }
    });
}
