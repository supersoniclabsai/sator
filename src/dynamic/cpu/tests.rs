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
    assert!(m.run_auto("main", &[0], Limits::default()).is_err());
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
    for src in [CHAIN, HIGHER, guard, "net def main(n:U32):U32\n n\nend"] {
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
    assert!(m.run_auto("main", &[1], Limits::default()).is_err());
}

#[test]
fn native_binary_is_standalone_and_honors_the_same_limits() {
    use std::{fs, process::Command, time::SystemTime};
    let module = compile(MIX);
    let limits = Limits::default();
    let code = module.rust_auto("main", limits).unwrap();
    assert!(code.contains("pub mod parallel"));
    assert!(code.contains("impl parallel::Code for Program"));
    assert!(!code.contains("include_str!") && !code.contains("mod machine"));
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
    for workers in [1, 4] {
        for (depth, seed) in [(0, 0), (3, 7), (13, u32::MAX), (16, 1)] {
            let result = Command::new(&app)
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
        let bad = Command::new(&app)
            .env("ROTAS_THREADS", invalid)
            .args(["1", "2"])
            .output()
            .unwrap();
        assert!(!bad.status.success() && bad.stdout.is_empty());
        assert!(String::from_utf8_lossy(&bad.stderr).contains("ROTAS_THREADS"));
    }
    fs::remove_file(src).unwrap();
    fs::remove_file(app).unwrap();
    fs::remove_dir(dir).unwrap();
}
