use crate::kernel;
use std::fs;
use std::process::Command;
use std::time::SystemTime;

const LOOP: &str = "kernel def advance(x:F32,y:F32) : F32
  return (x + y * 0.0078125) - x * 0.0009765625
end
kernel def worker(id:U32,lo:U32,hi:U32,rounds:U32,fail:U32) : U32
  state = 0
  for j in lo...hi
    x = float((id+j) & 63) / 127.0
    y = float((j*id) & 255) / 129.0
    for k in 0...rounds
      x = advance(x,y) + float(k) * 0.002
      y = advance(y,x) - float(j & 127) * 0.00001
    end
    if j == fail
      state = state / (fail - j)
    else
      state = (state ^ bits(x)) * 2654435761 + bits(y)
    end
  end
  return state
end
";

const CALL: &str = "kernel def main(lo:U32,hi:U32,rounds:U32,fail:U32) : U32
  answer = par_sum(29,worker,lo,hi,rounds,fail)
  return answer
end";

fn emit(src: &str) -> String {
    kernel::parse(&[("dispatch.sator", src)])
        .unwrap()
        .rust("main")
        .unwrap()
}

#[test]
fn short_steps_require_a_private_float_update() {
    let grouped = |init: &str, step: &str, result: &str| {
        emit(&format!(
            "kernel def item(id:U32,n:U32):U32
  acc = 0
  for i in 0...9
    x = {init}
    for j in 0...n
      {step}
    end
    acc = acc + {result}
  end
  return acc
end
kernel def main():U32
  return par_sum(16,item,41)
end"
        ))
        .contains("let st_groups")
    };
    assert!(grouped(
        "float(i)",
        "a = x\n      x = ((a + 0.5) * x) - 1.0",
        "bits(x)"
    ));
    assert!(!grouped("float(i)", "x = ((x + 0.5) * x) - 1.0", "bits(x)"));
    assert!(!grouped(
        "i",
        "a = float(i)\n      x = (x + j) * x + 1",
        "x"
    ));
    assert!(!grouped(
        "float(i)",
        "x = ((x + float(acc)) * x) - 1.0",
        "bits(x)"
    ));
}

#[test]
fn packing_declines_nonlocal_mutation_and_exceptions() {
    let source = format!("{LOOP}{CALL}");
    let packs = |s: &str| emit(s).contains("let st_groups");
    assert!(packs(&source));
    for rejected in [
        source.replace("(id+j)", "(id+state)"),
        source.replace("float(k)", "float(k+state)"),
        source.replace("float(k)", "float(k/id)"),
        source.replace("float(k)", "float(k%id)"),
        source.replace(
            "float(k)",
            "float(k)\n      id = id + 7\n      x = x + 0.25",
        ),
        source.replace("0...rounds", "0...j"),
        source.replace("state = 0", "state = 0\n  table = buffer(512,0)"),
        source.replace("x = advance", "state = state + 1\n      x = advance"),
        source.replace("if j == fail", "rounds = j\n    if j == fail"),
        source.replace("if j == fail", "swap(lo,hi)\n    if j == fail"),
        source.replace(
            "if j == fail",
            "if j == 0\n      break\n    end\n    if j == fail",
        ),
        source.replace("return (x +", "return advance(x,y) + (x +"),
        source.replace("return (x +", "return float(word(x) / word(y)) + (x +"),
        source.replace("return (x +", "a = buffer(2,0)\n  return (x +"),
        source.replace(
            "x = float((id",
            &format!(
                "{}x = float((id",
                (0..32)
                    .map(|k| format!("local{k} = id\n    "))
                    .collect::<String>()
            ),
        ),
    ] {
        assert!(!packs(&rejected), "{rejected}");
    }
}

#[test]
fn many_workers_keep_the_original_bodies_when_growth_would_exceed_the_budget() {
    use std::fmt::Write;
    let (helper, worker) = LOOP.split_once("kernel def worker").unwrap();
    // Long binding names in the private state force measurable growth without
    // needing to parse a large module or execute work during this test.
    let locals = |count| {
        let prefix = "private".repeat(16);
        (0..count)
            .map(|i| format!("{prefix}{i} = id\n    "))
            .collect::<String>()
    };
    let oversize = LOOP.replace("if j == fail", &format!("{}if j == fail", locals(150)));
    assert!(!emit(&(oversize + CALL)).contains("let st_groups"));
    const COUNT: usize = 32;
    let body = worker.replace("x = float((id", &format!("{}x = float((id", locals(26)));
    let mut source = helper.to_owned();
    let mut calls = String::new();
    for i in 0..COUNT {
        writeln!(source, "kernel def w{i}{body}").unwrap();
        writeln!(calls, "s = s + par_sum(1,w{i},0,4,2,5)").unwrap();
    }
    source.push_str("kernel def main() : U32\n  s = 0\n");
    let scalar = emit(&format!("{source}return s\nend"));
    let packed = emit(&format!("{source}{calls}return s\nend"));
    let main = format!("\nfn f{}(", COUNT + 1);
    let before = scalar.split_once(&main).unwrap().0;
    let after = packed.split_once(&main).unwrap().0;
    let accepted = after.matches("let st_groups").count();
    assert!((1..COUNT).contains(&accepted));
    assert!(after.len() <= before.len() + 1024 * 1024);
    let last = format!("\nfn f{COUNT}(");
    assert_eq!(
        before.split_once(&last).unwrap().1,
        after.split_once(&last).unwrap().1
    );
}

#[test]
fn compiled_maps_and_sums_keep_the_ordered_suffix_and_all_tails() {
    let scalar = LOOP.split_once("kernel def worker").unwrap().1;
    let control = format!(
        "{LOOP}kernel def reference{scalar}
kernel def main(lo:U32,hi:U32,rounds:U32,fail:U32) : U32
  x = par_map(29,worker,lo,hi,rounds,fail)
  y = par_sum(29,worker,lo,hi,rounds,fail)
  check = 0
  for id in 0...29
    ordered = reference(id,lo,hi,rounds,fail)
    if x[id] != ordered
      return 0
    end
    check = check + ordered
  end
  return select(check == y, 1, 0)
end"
    );
    let code = emit(&control);
    assert_eq!(code.matches("let st_groups").count(), 1);
    let path = std::env::temp_dir().join(format!(
        "sator-dispatch-{}-{}",
        std::process::id(),
        SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir(&path).unwrap();
    let src = path.join("packed.rs");
    let exe = path.join(format!("packed{}", std::env::consts::EXE_SUFFIX));
    fs::write(&src, code).unwrap();
    let compiler = std::env::var_os("SATOR_RUSTC")
        .or_else(|| std::env::var_os("RUSTC"))
        .unwrap_or_else(|| "rustc".into());
    let build = Command::new(&compiler)
        .args([
            "--edition=2021",
            "-Dwarnings",
            "-O",
            "-Coverflow-checks=yes",
        ])
        .arg(&src)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    for workers in ["1", "4"] {
        let run = |lo: u32, hi: u32, steps: u32, fail: u32| {
            Command::new(&exe)
                .args([lo, hi, steps, fail].map(|x| x.to_string()))
                .env("ROTAS_THREADS", workers)
                .output()
                .unwrap()
        };
        for (lo, hi, steps) in [
            (0, 0, 2),
            (u32::MAX, u32::MAX, u32::MAX),
            (1, 2, 0),
            (11, 1, 32),
            (5, 7, 2),
            (13, 16, 2),
            (8, 12, 0),
            (3, 8, 1),
            (3, 9, 3),
            (1, 12, 77),
            (u32::MAX - 11, u32::MAX, 9),
            (u32::MAX, 1, 16),
        ] {
            let answer = run(lo, hi, steps, u32::MAX);
            assert!(
                answer.status.success(),
                "{}",
                String::from_utf8_lossy(&answer.stderr)
            );
            assert_eq!(answer.stdout, b"1\n");
        }
        for fail in [1, 2, 3, 4, 5, 8, 9, 10] {
            let answer = run(1, 11, 4, fail);
            assert!(!answer.status.success() && answer.stdout.is_empty());
            assert!(String::from_utf8_lossy(&answer.stderr).contains("zero divisor"));
        }
        let early = run(0, u32::MAX, 1, 2);
        assert!(!early.status.success() && early.stdout.is_empty());
        assert!(String::from_utf8_lossy(&early.stderr).contains("zero divisor"));
    }
    fs::remove_file(src).unwrap();
    super::tests::remove_executable(&exe);
    fs::remove_dir(path).unwrap();
}
