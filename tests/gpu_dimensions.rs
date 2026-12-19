//! Check the same closed matrix and fault cases on native and GPU paths.
mod support;

use sator::kernel;
use std::process::Command;
use support::{Scratch, SATOR};

const MATRIX: &str = "kernel def cell(i:Fin(rows*width), rows:U32, width:U32):U32
  return (i*7+3) % 11
end
kernel def dot(r:Fin(rows), data:Vec(U32,rows*width), rows:U32, width:U32):U32
  total = 0.0
  for c in 0...width
    total = total + float(data[r*width+c]) * float(1+c%5)
  end
  return word(total)
end
kernel def matrix(rows:U32, width:U32):U32
  flat = par_map(width*rows,cell,rows,width)
  return par_sum(rows,dot,flat,rows,width)
end
kernel def main():U32
  return matrix(33,129)
end";

// Lane 128 is valid at the word boundary. Lane 129 would wrap to zero.
// Check this case in the second private storage emission pass too.
const LAST: &str = "kernel def lane(i:U32):Fin(i+4294967167)
  keep = buffer(32,1)
  return (i * keep[i%32]) % (i+4294967167)
end
kernel def read(i:U32, values:Array(U32)):U32
  return values[i]
end
kernel def main():U32
  v = par_map(129,lane)
  return par_sum(129,read,v)
end";

const PRODUCT: &str = "kernel def term(i:U32, x:U32, y:U32):Fin(x*y)
  return i%(x*y)
end
kernel def main():U32
  return par_sum(4095,term,65535,65537) + par_sum(4096,term,65535,65537) + par_sum(4097,term,65535,65537)
end";

const SPARSE: &str = "kernel def tested(a:Array(U32), n:U32):Fin(1+0*(len(a)+n))
  return 0 % (1+0*(len(a)+n))
end
kernel def active(i:U32, a:Array(U32)):U32
  n = select(i == 128,4294967294,4294967293)
  return 1 + select(i < 128,tested(a,n),0)
end
kernel def main():U32
  a = buffer(2,0)
  return tested(a,4294967293) + par_sum(129,active,a)
end";

const EMPTY: &str = "kernel def work(i:Fin(h*w), h:U32, w:U32):U32
  return i
end
kernel def plain(h:U32, w:U32):Array(U32)
  return par_map(h*w,work,h,w)
end
kernel def main():U32
  out = plain(65536,65536)
  return len(out)
end";

const MIXED: &str = "kernel def bad(i:U32, n:U32):Fin(n+1)
  return i%(n+1)
end
kernel def task(i:U32):U32
  a = buffer(2,1)
  if i == 2
    return a[i]
  end
  if i == 3
    return 1/(i-3)
  end
  return select(i == 128,bad(i,4294967295),0)
end
kernel def main():U32
  return par_sum(129,task)
end";

// This header is only used to inspect generated host source. No synthetic
// payload is passed to a driver.
fn emit(source: &str) -> (String, String, String) {
    let m = kernel::parse(&[("dims.sator", source)]).unwrap();
    let mut image = [0u8; 64];
    image[..9].copy_from_slice(b"\x7fELF\x02\x01\x01\x33\x07");
    image[16..20].copy_from_slice(&[2, 0, 190, 0]);
    image[48] = 75;
    (
        m.ptx("main").unwrap(),
        m.cuda("main").unwrap(),
        m.gpu_host("main", &image).unwrap(),
    )
}

fn before(text: &str, a: &str, b: &str) {
    let (_, tail) = text.split_once(a).unwrap_or_else(|| panic!("missing {a}"));
    assert!(tail.contains(b), "missing {b} after {a}");
}

#[test]
fn checks_survive_inlining_compaction_and_device_residence() {
    let (ptx, cuda, host) = emit(MATRIX);
    assert_eq!(ptx.matches("DIMENSION_OVERFLOW:").count(), 2);
    assert_eq!(ptx.matches("red.global.max.u32 [%status], 3;").count(), 2);
    assert_eq!(ptx.matches("setp.gt.u64").count(), 2);
    before(&ptx, "mul.wide.u32", "setp.gt.u64");
    before(&ptx, "bra DIMENSION_OVERFLOW;", "cvt.u32.u64");
    assert!(host.contains(".flat()") && cuda.contains(".flat()"));
    for h in [&cuda, &host] {
        before(h, "if (failure == 3u)", "if (failure != 0u)");
        before(h, "st_finish(flags);", "return StHeld{std::move(words)");
    }
    let (ptx, cuda, host) = emit(LAST);
    before(&ptx, "@%skip ret;", "setp.lt.u32");
    before(&ptx, "bra DIMENSION_OVERFLOW;", "st.shared.u32");
    before(&ptx, "bra DIMENSION_OVERFLOW;", "bra ZERO_DIVISOR;");
    before(&cuda, "if (position >= n) return;", "st_d0(failure, i)");
    before(&cuda, "failure = 3u;", "failure = 2u;");
    before(&host, "if (!n)", "st_driver.grid(n)");
    let (ptx, cuda, host) = emit(SPARSE);
    assert_eq!(ptx.matches("bra DIMENSION_OVERFLOW;").count(), 3);
    assert_eq!(ptx.matches("DIMENSION_OVERFLOW:").count(), 1);
    before(&ptx, "bra L", "bra DIMENSION_OVERFLOW;");
    before(&ptx, "bra DIMENSION_OVERFLOW;", "mul.wide.u32");
    before(&cuda, "failure = 3u;", "if (failure != 0u) return {};");
    for h in [&cuda, &host] {
        before(
            h,
            ".size() > UINT32_MAX",
            "throw std::runtime_error(\"dimension overflow\")",
        );
    }
}

#[test]
fn host_checks_empty_launch_and_unchanged_worker_image() {
    let (ptx, _, _) = emit(EMPTY);
    let (checked, cuda, host) = emit(&EMPTY.replace(":Array(U32)", ":Vec(U32,h*w)"));
    assert_eq!(ptx, checked);
    for h in [&cuda, &host] {
        before(
            h,
            "throw std::runtime_error(\"dimension overflow\")",
            "st_launch0(",
        );
    }
}

type Case = (&'static str, String, Result<u32, &'static str>);

fn cases() -> Vec<Case> {
    // The matrix dot products are small integers, exactly representable in F32.
    let dots = (0..33 * 129)
        .map(|i| (i * 7 + 3) % 11 * (1 + i % 129 % 5))
        .sum();
    let total = |n: u32| n * (n - 1) / 2;
    let overflow = Err("dimension overflow");
    vec![
        ("matrix", MATRIX.into(), Ok(dots)),
        ("partial", LAST.into(), Ok(total(129))),
        (
            "producer",
            LAST.replace("129,lane", "130,lane")
                .replace("129,read", "0,read"),
            overflow,
        ),
        (
            "threshold",
            PRODUCT.into(),
            Ok(total(4095) + total(4096) + total(4097)),
        ),
        (
            "wide",
            PRODUCT.replace("4095,term,65535,65537", "1,term,65536,65536"),
            overflow,
        ),
        ("skipped", SPARSE.into(), Ok(129)),
        ("helper", SPARSE.replace("i < 128", "i <= 128"), overflow),
        (
            "host",
            SPARSE.replace("tested(a,4294967293)", "tested(a,4294967294)"),
            overflow,
        ),
        ("empty", EMPTY.into(), Ok(0)),
        (
            "result",
            EMPTY.replace(":Array(U32)", ":Vec(U32,h*w)"),
            overflow,
        ),
        ("mixed", MIXED.into(), overflow),
    ]
}

#[cfg(feature = "cuda-tests")]
fn gpu(dir: &Scratch) {
    dir.run(
        SATOR,
        &["build", "main.sator", "--target", "cuda", "-o", "ptx"],
        true,
    );
    dir.run(SATOR, &["cuda", "main.sator", "-o", "unit.cu"], true);
    dir.run(
        "nvcc",
        &[
            "-std=c++17",
            "-O3",
            "--fmad=false",
            "--ftz=false",
            "--prec-div=true",
            "--prec-sqrt=true",
            "-arch=sm_75",
            "unit.cu",
            "-o",
            "cuda",
        ],
        true,
    );
}

#[test]
fn numerical_results_and_error_publication() {
    for (name, source, expected) in cases() {
        emit(&source);
        let dir = Scratch::new(&format!("gpu-dimension-{name}"));
        dir.file("main.sator", &source);
        dir.run(SATOR, &["build", "main.sator", "-o", "cpu"], true);
        #[cfg(feature = "cuda-tests")]
        gpu(&dir);
        let programs: &[&str] = if cfg!(feature = "cuda-tests") {
            &["cpu", "ptx", "cuda"]
        } else {
            &["cpu"]
        };
        for &program in programs {
            let run = Command::new(dir.0.join(program))
                .env("ROTAS_THREADS", "1")
                .output()
                .unwrap();
            let error = String::from_utf8_lossy(&run.stderr);
            match expected {
                Ok(n) => {
                    assert!(run.status.success(), "{name} {program}: {error}");
                    assert_eq!(run.stdout, format!("{n}\n").as_bytes(), "{name} {program}");
                }
                Err(message) => {
                    assert!(
                        !run.status.success() && run.stdout.is_empty(),
                        "{name} {program}"
                    );
                    // The serial CPU reaches the first bad lane. Both device
                    // paths take the maximum across all first failures.
                    let message = if name == "mixed" && program == "cpu" {
                        "index out of bounds"
                    } else {
                        message
                    };
                    assert!(error.contains(message), "{name} {program}: {error}");
                }
            }
        }
    }
}
