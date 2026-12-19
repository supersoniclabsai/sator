use crate::kernel;
use std::fs;
use std::process::Command;
use std::time::SystemTime;

// Test the code embedded into the generated executable, with a separate
// worker configuration so tests may run concurrently.
#[allow(dead_code)]
mod runtime {
    include!("../rotas.rs");

    fn run() -> Result<String, &'static str> {
        unreachable!()
    }

    #[test]
    fn dynamic_chunks_are_exclusive_and_nesting_restores_the_caller() {
        WORKERS.set(5).unwrap();
        assert_eq!(team(8192, true), 1);
        assert_eq!(team(4, false), 4);
        assert_eq!(team(100_000, true), 5);
        for n in [0, 1, 2, 3, 4, 7, 19, 1003, 65_535] {
            for cheap in [false, true] {
                let calls = (0..n).map(|_| AtomicUsize::new(0)).collect::<Vec<_>>();
                let output = map(n, cheap, |i| {
                    calls[i as usize].fetch_add(1, Relaxed);
                    i.wrapping_mul(0xf1234567)
                });
                let expected = (0..n)
                    .map(|i| i.wrapping_mul(0xf1234567))
                    .collect::<Vec<_>>();
                assert_eq!(output, expected);
                assert!(calls.iter().all(|v| v.load(Relaxed) == 1));
                assert_eq!(
                    sum(n, cheap, |i| i.wrapping_mul(0xf1234567)),
                    expected.into_iter().fold(0, u32::wrapping_add)
                );
            }
            let lanes = map4(n, |i| i, |j| [j, j + 1, j + 2, j + 3]);
            assert_eq!(lanes, (0..n).collect::<Vec<_>>());
        }
        let rows = map(37, false, |i| {
            assert_eq!(team(10000, false), 1);
            sum(13, false, |j| i + j)
        });
        assert_eq!(rows, (0..37).map(|i| 13 * i + 78).collect::<Vec<_>>());
        assert!(!LOCAL.get());
        let panic = std::panic::catch_unwind(|| local(|| panic!("abort")));
        assert!(panic.is_err() && !LOCAL.get());
        assert_eq!(team(37, false), 5);
    }
}

const RECURRENCE: &str = "kernel def advance(x:F32, y:F32) : F32
  return sqrt(x*x + (y*y + 0.25)) / (1.0 + abs(y))
end
kernel def run_steps(i:U32, n:U32) : Tuple(U32, U32)
  x = float(i) / 31.0
  y = float(i+1) / 127.0
  for k in 0...n
    a = advance(x,y)
    b = advance(y,x)
    x = a + float(k) / 129.0
    y = (b - x) * 0.75
    y = advance(y, x) - advance(x, b)
  end
  return pack(bits(x), bits(y))
end
kernel def main(size:U32, steps:U32) : U32
  actual = par_map(size, run_steps, steps)
  for j in 0...size
    check = run_steps(j, steps)
    if actual[j].0 != check.0 || actual[j].1 != check.1
      return 0
    end
  end
  return 1
end";

const GRID: &str = "kernel def sweep(n:U32, cells:Mut(U32)) : Unit
  for p in 0...n
    col = p & 7
    row = p >> 3
    x = p - select(col == 0, 0, 1)
    y = p + select(col == 7, 0, 1)
    a = p - select(row == 0, 0, 8)
    b = p + select(row == 3, 0, 8)
    cells[p] = p + cells[x]*7 + cells[y]*5 + cells[a]*3 + cells[b]*17 + col + row
  end
end
kernel def main(n:U32) : U32
  x = buffer(n, 127)
  y = buffer(n, 127)
  grid(n, x)
  sweep(32, y)
  for i in 0...32
    if x[i] != y[i]
      return 0
    end
  end
  return 1
end";

fn grid_source() -> String {
    let helper = GRID
        .split("kernel def main")
        .next()
        .unwrap()
        .replace("sweep(", "grid(")
        .replace("0...n", "0...32");
    helper + GRID
}

fn emit(src: &str) -> String {
    kernel::parse(&[("thread.sator", src)])
        .unwrap()
        .rust("main")
        .unwrap()
}

#[test]
fn maps_require_total_uniform_steps_and_exact_grid_guards() {
    let packed = emit(RECURRENCE);
    assert!(packed.contains("map4(n,"));
    assert!(packed.contains("fn st_helper0("));
    for source in [
        RECURRENCE.replace("0...n", "0...i"),
        RECURRENCE.replace("x = float(i)", "n = i\n  x = float(i)"),
        RECURRENCE.replace("float(k)", "float(k / i)"),
        RECURRENCE.replace("x = float(i)", "v = buffer(8, i)\n  x = float(i)"),
        RECURRENCE.replace("return sqrt", "return advance(x,y) + sqrt"),
    ] {
        assert!(!emit(&source).contains("map4(n,"));
    }
    let grid = grid_source();
    assert_eq!(emit(&grid).matches("for st_row in").count(), 1);
    for source in [
        grid.replace("0...32", "0...31"),
        grid.replace("p >> 3", "p >> 2"),
        grid.replace("row == 3", "row == 4"),
        grid.replace("x = p -", "col = 0\n    x = p -"),
        grid.replace("col == 0, 0, 1", "col == 0, 0, 2"),
        grid.replace(
            "cells[p] = p",
            "if p == 1\n      break\n    end\n    cells[p] = p",
        ),
    ] {
        assert!(!emit(&source).contains("for st_row in"));
    }
}

#[test]
fn compiled_lanes_match_scalar_bits_and_in_place_grid_order() {
    let path = std::env::temp_dir().join(format!(
        "sator-thread-{}-{}",
        std::process::id(),
        SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir(&path).unwrap();
    let compiler = std::env::var_os("SATOR_RUSTC")
        .or_else(|| std::env::var_os("RUSTC"))
        .unwrap_or_else(|| "rustc".into());
    for (name, src) in [("packed", RECURRENCE.to_owned()), ("grid", grid_source())] {
        let code = path.join(format!("{name}.rs"));
        let exe = path.join(format!("{name}{}", std::env::consts::EXE_SUFFIX));
        fs::write(&code, emit(&src)).unwrap();
        let result = Command::new(&compiler)
            .args(["--edition=2021", "-Dwarnings", "-O"])
            .arg(&code)
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        for workers in ["1", "4"] {
            let run = |args: &[&str]| {
                Command::new(&exe)
                    .args(args)
                    .env("ROTAS_THREADS", workers)
                    .output()
                    .unwrap()
            };
            if name == "packed" {
                for args in [
                    ["0", "1"],
                    ["1", "17"],
                    ["12", "0"],
                    ["33", "129"],
                    ["34", "19"],
                    ["35", "21"],
                ] {
                    let result = run(&args);
                    assert!(result.status.success());
                    assert_eq!(result.stdout, b"1\n");
                }
            } else {
                assert_eq!(run(&["32"]).stdout, b"1\n");
                let fail = run(&["31"]);
                assert!(!fail.status.success() && fail.stdout.is_empty());
                assert!(String::from_utf8_lossy(&fail.stderr).contains("index out of bounds"));
            }
        }
        fs::remove_file(code).unwrap();
        super::tests::remove_executable(&exe);
    }
    fs::remove_dir(path).unwrap();
}
