mod support;
use sator::kernel;
use std::process::Command;
use support::{Scratch, SATOR};

const RANGE: &str = include_str!("../examples/recursive_sum.sator");

#[test]
fn balanced_tree_uses_the_device_and_preserves_nonmatching_calls() {
    let m = kernel::parse(&[("range", RANGE)]).unwrap();
    assert_eq!(m.len(), 2);
    let ptx = m.ptx("main").unwrap();
    assert!(ptx.contains(".entry st_worker_2("));
    assert!(ptx.contains(".entry st_reduce("));
    assert!(m.cuda("main").unwrap().contains("st_launch2"));
    for (old, new) in [
        ("lo <= 1", "lo <= 2"),
        ("lo) / 2", "lo) / 3"),
        ("mid, scale) +", "mid, scale + 1) +"),
        ("mid, scale) +", "mid, scale) -"),
        ("total(mid, hi", "total(mid + 1, hi"),
        ("total(lo, mid", "total(0, mid"),
    ] {
        let src = RANGE.replace(old, new);
        assert_ne!(src, RANGE);
        let m = kernel::parse(&[("near", &src)]).unwrap();
        assert!(
            m.ptx("main")
                .unwrap_err()
                .contains("must reach par_map or par_sum"),
            "{new}"
        );
    }
}

#[test]
fn recursive_and_parallel_results_match_across_wrapping_bounds() {
    let dir = Scratch::new("range-parallel");
    // A sequential reference with the same mathematical split expressed as
    // a shift. It is intentionally distinct from the pattern being tested.
    let source = r#"
kernel def sum_tree(lo:U32,hi:U32,a:Array(U32),st_base_0:U32):U32
  if hi-lo <= 1
    return (lo ^ hi) + a[lo & 3] * st_base_0
  end
  mid = lo + (hi-lo)/2
  return sum_tree(lo,mid,a,st_base_0) + sum_tree(mid,hi,a,st_base_0)
end
"#;
    let reference = source
        .replace("sum_tree", "reference")
        .replace("(hi-lo)/2", "((hi-lo) >> 1)");
    let main = r#"
kernel def main():Bool
  a=buffer(4,17)
  a[2]=0xffffffff
  for i in 0...128
    lo=0xfffffff0 + i
    hi=lo+i
    if sum_tree(lo,hi,a,29) != reference(lo,hi,a,29)
      return false
    end
  end
  return sum_tree(4294967289,65530,a,31) == reference(4294967289,65530,a,31)
end"#;
    let src = format!("{source}{reference}{main}");
    dir.file("range.sator", &src);
    dir.run(SATOR, &["build", "range.sator", "-o", "tree"], true);
    for workers in ["1", "4"] {
        let output = Command::new(dir.0.join("tree"))
            .env("ROTAS_THREADS", workers)
            .output()
            .unwrap();
        assert!(output.status.success(), "{:?}", output.stderr);
        assert_eq!(output.stdout, b"1\n");
    }
}
