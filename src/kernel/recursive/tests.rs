//! Exercise the native schedule and compile the very same typed tree
//! used by the CUDA and PTX emitters to a host executable for comparison.
use crate::kernel;
use std::fs;
use std::process::Command;

const ORDERED: &str = include_str!("../../../examples/ordered_tree.sator");

#[allow(dead_code)]
mod runtime {
    include!("../rotas.rs");

    fn run() -> Result<String, &'static str> {
        unreachable!()
    }

    #[test]
    fn fork_workers_are_bounded_distinct_and_restore_nesting() {
        WORKERS.set(5).unwrap();
        fn collect(ids: &Mutex<Vec<thread::ThreadId>>) {
            let n = branch_budget();
            assert_eq!(team(100, false), 1);
            if n == 1 {
                ids.lock().unwrap().push(thread::current().id());
            } else {
                fork_join(|| collect(ids), || collect(ids));
                assert_eq!(branch_budget(), n);
            }
        }
        let ids = Mutex::new(Vec::new());
        subtree(5, || collect(&ids));
        let mut unique = std::collections::HashSet::new();
        for id in ids.into_inner().unwrap() {
            assert!(unique.insert(id));
        }
        assert_eq!(unique.len(), 5);
        assert_eq!(branch_budget(), 5);
        assert!(!LOCAL.get());
        let nested = map(11, false, |_| fork_join(branch_budget, branch_budget));
        assert_eq!(nested, vec![(1, 1); 11]);
        let failure = std::panic::catch_unwind(|| fork_join(|| 1, || panic!("failed subtree")));
        assert!(failure.is_err());
        assert!(!LOCAL.get());
        assert_eq!(branch_budget(), 5);
        assert_eq!(fork_join(|| 7, || 3), (7, 3));
    }
}

fn verify_both(source: &str, cases: &[(u32, u32)]) {
    let module = kernel::parse(&[("tree.sator", source)]).unwrap();
    let native = module.rust("main").unwrap();
    assert!(native.contains("fork_join(|| f"));
    let lifted = module.device_trees().rust("main").unwrap();
    assert!(lifted.contains("st_tree_") && lifted.contains("map(n,"));
    let path = std::env::temp_dir().join(format!(
        "sator-tree-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    fs::create_dir(&path).unwrap();
    for (kind, code) in [("native", native), ("levels", lifted)] {
        let filename = path.join(format!("{kind}.rs"));
        fs::write(&filename, code).unwrap();
        let exe = path.join(format!("{kind}{}", std::env::consts::EXE_SUFFIX));
        let compiler = std::env::var_os("SATOR_RUSTC")
            .or_else(|| std::env::var_os("RUSTC"))
            .unwrap_or_else(|| "rustc".into());
        let built = Command::new(compiler)
            .current_dir(&path)
            .args(["--edition=2021", "-Dwarnings", "-O"])
            .arg(&filename)
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap();
        assert!(
            built.status.success(),
            "{kind}: {}",
            String::from_utf8_lossy(&built.stderr)
        );
        for workers in ["1", "3", "4"] {
            for &(n, expected) in cases {
                let out = Command::new(&exe)
                    .env("ROTAS_THREADS", workers)
                    .arg(n.to_string())
                    .output()
                    .unwrap();
                assert!(
                    out.status.success(),
                    "{kind} n={n}: {}",
                    String::from_utf8_lossy(&out.stderr)
                );
                assert_eq!(
                    String::from_utf8(out.stdout).unwrap(),
                    format!("{expected}\n"),
                    "{kind}, {workers} workers, n={n}"
                );
            }
        }
    }
    fs::remove_dir_all(&path).unwrap();
}

#[test]
fn ragged_f64_tree_captures_and_depth_cutoff() {
    fn oracle(n: u32, x: f64, y: f64) -> f64 {
        if n <= 1 {
            return x - y;
        }
        oracle(n - 1, y + f64::from(n), x) - oracle(n - 2, y, x + f64::from(n))
    }
    let source = ORDERED
        .replace("main()", "main(k: U32)")
        .replace("tree(15,", "tree(k,")
        .replace(
            "word(abs(tree(k, 2.0f64, 9.0f64)))",
            "bits_hi(tree(k, 2.0f64, 9.0f64)) ^ bits_lo(tree(k, 2.0f64, 9.0f64))",
        );
    let cases = [0, 1, 2, 3, 7, 12, 15, 17, 18].map(|n| {
        let bits = oracle(n, 2., 9.).to_bits();
        (n, (bits >> 32) as u32 ^ bits as u32)
    });
    verify_both(&source, &cases);
    let m = kernel::parse(&[("tree.sator", ORDERED)]).unwrap();
    let ptx = m.ptx("main").unwrap();
    assert!(ptx.contains("paths_2") && ptx.contains("merge_2"));
    assert!(ptx.matches("sub.rn.f64").count() >= 2);
    let cuda = m.cuda("main").unwrap();
    assert!(cuda.contains("st_launch2(") && cuda.contains("st_launch3("));
}

#[test]
fn nonassociative_word_tree_arrays_and_fresh_names() {
    let src = "kernel def walk(n:U32, st_tree_lane:U32, arr:Array(U32)):U32
  if n < 2
    return arr[st_tree_lane & 3] ^ n
  else
    st_tree__level = st_tree_lane * 17 + n
    return walk(n / 2,st_tree__level,arr) - walk(n / 3,st_tree_lane + 5,arr)
  end
end
kernel def main(n:U32):U32
  a = buffer(4,37)
  a[1] = 0xffffffff
  a[3] = 0x80000000
  return walk(n,0xffffffff,a)
end";
    fn seq(n: u32, x: u32) -> u32 {
        if n < 2 {
            return [37, u32::MAX, 37, 0x80000000][(x & 3) as usize] ^ n;
        }
        seq(n / 2, x.wrapping_mul(17).wrapping_add(n)).wrapping_sub(seq(n / 3, x.wrapping_add(5)))
    }
    let cases = [0, 1, 2, 7, 44, 256, 4009, 131072].map(|n| (n, seq(n, u32::MAX)));
    verify_both(src, &cases);
    let entry = src
        .replace("main(n:U32)", "main()")
        .replace("  a = buffer", "  n = 4009\n  a = buffer");
    let m = kernel::parse(&[("walk", &entry)]).unwrap();
    assert!(m.ptx("main").unwrap().contains("merge_"));
    assert!(m.cuda("main").unwrap().contains("st_launch3("));
}

#[test]
fn preserve_borrows_short_circuiting_and_unsupported_steps() {
    for src in [
        "kernel def f(n:U32,a:Mut(U32)):U32\nif n == 0\na[0]=a[0]+1\nreturn a[0]\nend\nreturn f(n-1,a)-f(n-1,a)\nend\nkernel def main():U32\na=buffer(1,0)\nreturn f(4,a)\nend",
        "kernel def f(n:U32):Bool\nif n == 0\nreturn false\nend\nreturn f(n-1) && f(n)\nend\nkernel def main():U32\nreturn select(f(4),1,0)\nend",
    ] {
        let m=kernel::parse(&[("effects",src)]).unwrap();
        assert!(!m.rust("main").unwrap().contains("fork_join(|| f"));
        assert!(m.ptx("main").is_err());
    }
    for bad in ["n - 3", "n / 1", "n / 0", "n + 1", "n", "n - 0"] {
        let src = ORDERED.replace("n - 2", bad);
        let m = kernel::parse(&[("invalid", &src)]).unwrap();
        assert!(
            m.ptx("main")
                .unwrap_err()
                .contains("must reach par_map or par_sum"),
            "{bad}"
        );
    }
}
