//! Typed consumers of a private U32 stream and the eager shape fallback.
mod support;

use sator::kernel;
use std::process::Command;
use support::{Scratch, SATOR};

fn program(ty: &str, term: &str) -> String {
    format!(
        "kernel def plain(i:U32):U32
  return i
end
kernel def seeded(i:U32, seed:U32):U32
  return i + seed
end
kernel def reduce(b:U32, data:Array(U32), width:U32):{ty}
  total = {ty}(0)
  first = b * width
  for k in first...first + width
    total = total + ({term})
  end
  return total
end
kernel def main(n:U32, blocks:U32, width:U32, seed:U32):{ty}
  if seed == 0
    stream = par_map(n, plain)
    return par_sum(blocks, reduce, stream, width)
  end
  values = par_map(n, seeded, seed)
  result = par_sum(blocks, reduce, values, width)
  return result
end"
    )
}

#[test]
fn typed_totals_use_the_same_reducer_in_both_branches() {
    for (ty, op, term, bias) in [
        ("I32", "sum", "I32(data[k]) - 100000i32", -100000i128),
        ("I64", "sum64", "I64(data[k]) - 4294967296i64", -(1 << 32)),
        ("U64", "sum64", "U64(data[k]) + 4294967296u64", 1 << 32),
        (
            "Nat",
            "sum_nat",
            "Nat(data[k]) + 18446744073709551616nat",
            1 << 64,
        ),
    ] {
        let source = program(ty, term);
        let module = kernel::parse(&[("tiles.sator", &source)]).unwrap();
        let generated = module.rust("main").unwrap();
        assert_eq!(generated.matches("checked_mul(st_width)").count(), 2);
        assert_eq!(
            generated.matches(&format!("{op}(st_blocks,false,")).count(),
            4
        );
        let dir = Scratch::new(&format!("tile-{ty}"));
        dir.file("tiles.sator", &source);
        dir.run(SATOR, &["build", "tiles.sator", "-o", "app"], true);
        let run = |n: u32, blocks: u32, width: u32, seed: u32, threads: &str| {
            Command::new(dir.0.join("app"))
                .args([n, blocks, width, seed].map(|x| x.to_string()))
                .env("ROTAS_THREADS", threads)
                .output()
                .unwrap()
        };
        for threads in ["1", "4"] {
            for seed in [0, 19] {
                for (n, blocks, width) in [
                    (0, 0, 256),
                    (512, 4, 128),
                    (16384, 64, 256),
                    (17219, 67, 257),
                    (16384, 63, 256),
                    (65536, 256, 256),
                ] {
                    let count = i128::from(blocks * width);
                    let total = count * (count - 1) / 2 + count * (bias + i128::from(seed));
                    let expected = match ty {
                        "I32" => (total as i32).to_string(),
                        "I64" => (total as i64).to_string(),
                        "U64" => (total as u64).to_string(),
                        _ => total.to_string(),
                    };
                    let out = run(n, blocks, width, seed, threads);
                    assert!(
                        out.status.success(),
                        "{}",
                        String::from_utf8_lossy(&out.stderr)
                    );
                    assert_eq!(
                        out.stdout,
                        format!("{expected}\n").as_bytes(),
                        "{ty}/{n}/{seed}/{threads}"
                    );
                }
                let failed = run(16384, 65, 256, seed, threads);
                assert!(!failed.status.success() && failed.stdout.is_empty());
                assert!(String::from_utf8_lossy(&failed.stderr).contains("index out of bounds"));
            }
        }
    }
}
