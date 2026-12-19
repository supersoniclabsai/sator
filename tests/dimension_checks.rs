//! Native dimension checks must survive worker and schedule selection.
mod support;

use sator::kernel;
use std::process::Command;
use support::{Scratch, SATOR};

fn build(label: &str, source: &str) -> Scratch {
    let dir = Scratch::new(label);
    dir.file("main.sator", source);
    dir.run(SATOR, &["build", "main.sator", "-o", "app"], true);
    dir
}

fn check(dir: &Scratch, threads: &str, args: &[u32], expected: Result<u32, &str>) {
    let out = Command::new(dir.0.join("app"))
        .env("ROTAS_THREADS", threads)
        .args(args.iter().map(u32::to_string))
        .output()
        .unwrap();
    let diagnostic = String::from_utf8_lossy(&out.stderr);
    match expected {
        Ok(value) => {
            assert!(out.status.success(), "{args:?}: {diagnostic}");
            assert_eq!(out.stdout, format!("{value}\n").as_bytes(), "{args:?}");
        }
        Err(message) => {
            assert!(!out.status.success() && out.stdout.is_empty(), "{args:?}");
            assert!(diagnostic.contains(message), "{args:?}: {diagnostic}");
        }
    }
}

#[test]
fn validate_cli_and_every_invoked_method_before_its_body() {
    let app = build(
        "dimension-entry",
        "kernel def empty(data:Array(U32), n:U32):Vec(U32,0*(n+len(data)))
  return buffer(0*(n+len(data)), 7)
end
kernel def lane(i:U32, n:U32):Fin(n+1)
  return i % (n + 1)
end
kernel def main(i:Fin(rows*cols+1), rows:U32, cols:U32, n:U32, mode:U32):U32
  if mode == 1
    data = buffer(2, 3)
    result = empty(data, n)
    return len(result)
  end
  if mode == 2
    return par_sum(i, lane, n)
  end
  if mode == 3
    return lane(3, n + 1)
  end
  return select(mode == 4, lane(i, n), i)
end",
    );
    let max = u32::MAX;
    let overflow = Err("dimension overflow");
    check(&app, "1", &[max - 1, max - 1, 1, max, 0], Ok(max - 1));
    check(&app, "1", &[7, 2, 3, 0, 0], Err("input outside Fin bound"));
    check(&app, "1", &[0, max, 1, 0, 0], overflow);
    check(&app, "1", &[0, 65536, 65536, 0, 0], overflow);
    check(&app, "1", &[0, 0, 0, max - 2, 1], Ok(0));
    check(&app, "1", &[0, 0, 0, max - 1, 1], overflow);
    // Passing a wrapped data word is legal. Applying a size operation to
    // the resulting word has its own check inside the callee.
    check(&app, "1", &[0, 0, 0, max, 3], Ok(0));
    check(&app, "1", &[0, 0, 0, max, 4], overflow);
    for threads in ["1", "4"] {
        check(&app, threads, &[0, 2, 4, max, 2], Ok(0));
        check(&app, threads, &[8, 2, 4, max, 2], overflow);
        check(&app, threads, &[8, 2, 4, 2, 2], Ok(7));
    }
}

#[test]
fn packed_workers_cannot_skip_a_computed_signature() {
    let step = "    x = x * 5 + k + i\n".repeat(12);
    let src = format!(
        "kernel def item(i:Fin(n+5), n:U32):U32
  x = i
  for k in 0...2
{step}  end
  return x
end
kernel def ordered(i:Fin(n+5), n:U32):U32
  total = 0
  for j in 0...8
    x = i + j
    for k in 0...2
      x = x + k + i + j + x + 5 + x
    end
    total = total + x
  end
  return total
end
kernel def main(n:U32, mode:U32):U32
  if mode == 1
    return par_sum(n+5, ordered, n)
  end
  values = par_map(n+5,item,n)
  return len(values)
end"
    );
    let emit = |s: &str| {
        kernel::parse(&[("worker.sator", s)])
            .unwrap()
            .rust("main")
            .unwrap()
    };
    let plain = src.replace("Fin(n+5)", "U32");
    assert!(emit(&plain).contains("fn st_lanes"));
    let via_helper = plain.replace(
        "  return x\n",
        "  return x + select(i < n+5, bound(i,n), 0)\n",
    ) + "\nkernel def bound(i:Fin(n+5),n:U32):U32\n  return i\nend";
    assert!(emit(&via_helper.replace("Fin(n+5)", "U32")).contains("fn st_lanes"));
    assert!(!emit(&via_helper).contains("fn st_lanes"));
    let guarded = emit(&src);
    assert!(!guarded.contains("fn st_lanes"));
    // Replacing the body with an ordered loop must leave preflight in place.
    assert!(guarded.contains("let st_groups ="));
    let app = build("dimension-worker", &src);
    for threads in ["1", "4"] {
        check(&app, threads, &[0, 0], Ok(5));
        for mode in [0, 1] {
            // n + 5 wraps to zero or four in the data expression. Only
            // actual invocations must check the worker's own dimension.
            check(&app, threads, &[u32::MAX - 4, mode], Ok(0));
            check(&app, threads, &[u32::MAX, mode], Err("dimension overflow"));
        }
    }
}

#[test]
fn range_lowering_preserves_recursive_entry_checks() {
    let src = "kernel def span(lo:U32, hi:U32, n:U32, x:Fin(n+1)):U32
  if hi-lo <= 1
    return lo + x
  end
  mid = lo + (hi-lo)/2
  return span(lo,mid,n,x) + span(mid,hi,n,x)
end
kernel def main(n:U32, x:Fin(n+1)):U32
  return span(0,8,n,x)
end";
    let fork = |s: &str| {
        kernel::parse(&[("range.sator", s)])
            .unwrap()
            .rust("main")
            .unwrap()
            .contains("fork_join(|| f")
    };
    assert!(fork(src));
    assert!(!fork(&src.replace("Fin(n+1)", "U32")));
}

#[test]
fn private_tiles_do_not_rebase_a_refined_reader() {
    let src = "kernel def value(i:U32):U32
  return i
end
kernel def page(b:U32, data:Array(U32), width:Fin(len(data))):U32
  total = 0
  first = b * width
  for i in first...first+width
    total = total + data[i]
  end
  return total
end
kernel def main():U32
  stream = par_map(16384,value)
  return par_sum(64,page,stream,256)
end";
    let tiled = |s: &str| {
        kernel::parse(&[("reader.sator", s)])
            .unwrap()
            .rust("main")
            .unwrap()
            .contains("checked_mul(st_width)")
    };
    assert!(tiled(&src.replace("Fin(len(data))", "U32")));
    assert!(!tiled(src));
    let app = build("dimension-reader", src);
    check(&app, "4", &[], Ok(16384 * 16383 / 2));
}

#[test]
fn gpu_checks_computed_dimensions_and_erases_simple_witnesses() {
    let plain = "kernel def witness(n:U32, i:Fin(n)):Sigma(k:U32,Fin(k))
  return pack(n,i)
end
kernel def item(i:Fin(n), n:U32):U32
  p = witness(n,i)
  return p.0 + p.1
end
kernel def main():U32
  return par_sum(5,item,5)
end";
    let m = kernel::parse(&[("witness.sator", plain)]).unwrap();
    assert!(!m.cuda("main").unwrap().contains("dimension overflow"));
    assert!(!m.ptx("main").unwrap().contains("DIMENSION_OVERFLOW"));
    assert!(!m.rust("main").unwrap().contains("dimension overflow"));
    let computed = "kernel def lane(i:Fin(n*3), n:U32):U32
  return i
end
kernel def main():U32
  return par_sum(15,lane,5)
end";
    let m = kernel::parse(&[("gpu.sator", computed)]).unwrap();
    assert!(m.cuda("main").unwrap().contains("failure = 3u;"));
    assert!(m.ptx("main").unwrap().contains("bra DIMENSION_OVERFLOW;"));
    assert!(m.gpu_host("main", &[]).unwrap_err().contains("CUDA ELF"));
}
