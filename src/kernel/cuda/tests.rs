use super::super::parse;

fn cuda(text: &str) -> Result<String, String> {
    parse(&[("kernel.sator", text)])?.cuda("main")
}

const LANES: &str = "\
kernel def task(i:U32, xs:Array(F32)) : Tuple(U32,F32,Bool)
  y = select(i < len(xs), xs[i], 0.0)
  return pack(i << 33, max(y, -0.0), y <= 0.0)
end
kernel def main() : U32
  xs = buffer(128, as_float(0x7fa00001))
  rows = par_map(129, task, xs)
  last = rows[128]
  return last.0 + bits(last.1) + select(last.2,1,0)
end";

#[test]
fn ordered_tuple_fields_host_completion_and_private_identity() {
    let src = cuda(LANES).unwrap();
    assert_eq!(
        src,
        cuda(&LANES.replace("task", "valid_guest_name")).unwrap()
    );
    assert!(!src.contains("valid_guest_name"));
    for marker in [
        "if (position >= n) return;",
        "words[0ull * n + i]",
        "words[1ull * n + i]",
        "words[2ull * n + i]",
        "cudaDeviceSynchronize()",
        "if (failure) { atomicMax(flags, failure); return; }",
        "return 0x7fc00000u;",
        "st_max(",
        "& 31u",
        "st_entry()",
    ] {
        assert!(src.contains(marker), "{marker}");
    }
    assert!(src.find("st_finish(flags);").unwrap() < src.find("words.download();").unwrap());
}

const ROWS: &str = "\
kernel def make(i:U32):U32
  return i + 1
end
kernel def row(i:U32,x:Array(U32)):Array(U32)
  r = buffer(3, 0)
  r[2] = x[i]
  return r
end
kernel def at(i:U32,t:Array(Array(U32))):U32
  return t[i][2]
end
kernel def main():U32
  x = par_map(129,make)
  rows = par_map(129,row,x)
  return par_sum(129,at,rows)
end";

#[test]
fn resident_views_are_single_use_and_checked_before_reuse() {
    let src = cuda(ROWS).unwrap();
    assert_eq!(src.matches("<true>(").count(), 3);
    assert_eq!(src.matches(".words.release();").count(), 2);
    for marker in [
        ".flat()",
        ".rows()",
        "output[j*lanes+lane]",
        "cudaMemset(flags.p, 0, sizeof(StWord))",
        ".stride * ",
        "if (planes) return {p + i, width, n};",
    ] {
        assert!(src.contains(marker), "{marker}");
    }
    let multi = cuda(&ROWS.replace(
        "  return par_sum",
        "  a = len(rows) + len(x)\n  return par_sum",
    ))
    .unwrap();
    assert_eq!(multi.matches("<true>(").count(), 1); // only the sum itself
}

#[test]
fn host_nested_write_checks_and_borrows_original_row() {
    let src = cuda(&ROWS.replace(
        "  return par_sum(129,at,rows)",
        "  rows[0][2] = rows[1][2]\n  return rows[0][2]",
    ))
    .unwrap();
    assert_eq!(src.matches("auto& t").count(), 3);
    assert_eq!(src.matches(".at(2u)").count(), 3);
    assert!(src.contains(".at(2u) = t"));
}

#[test]
fn bounded_private_workspace_and_same_scope_swap() {
    let src = cuda(
        "\
kernel def work(i:U32):U32
  a = buffer(16384, 0)
  b = buffer(16384, 1)
  swap(a,b)
  return a[i]
end
kernel def main():U32
  return par_sum(8,work)
end",
    )
    .unwrap();
    assert!(src.contains("32768ull * n > 268435456ull"));
    assert!(src.contains("pool0 + 16384ull * i"));
    assert!(src.contains("pool1 + 16384ull * i"));
}

#[test]
fn no_recursive_dynamic_or_escaping_worker_storage() {
    for body in [
        "return task(i)",
        "return par_sum(i,task)",
        "b=buffer(i,1)\nreturn b[0]",
        "b=buffer(65537,1)\nreturn b[0]",
        "b=buffer(8192,1)\nc=buffer(0,0)\nreturn len(c)",
        "b=buffer(8,1)\nb=buffer(10,3)\nreturn b[0]",
        "b=buffer(8,1)\nif i==0\nc=buffer(8,1)\nswap(b,c)\nend\nreturn b[0]",
        "return bits(float(i) % 0.1)",
    ] {
        let text=format!("kernel def task(i:U32) : U32\n{body}\nend\nkernel def main() : U32\nreturn par_sum(16,task)\nend");
        assert!(
            parse(&[("case", &text)]).unwrap().cuda("main").is_err(),
            "{body}"
        );
    }
    assert!(cuda("kernel def main():U32\nreturn 8\nend").is_err());
    assert!(parse(&[("case", LANES)]).unwrap().cuda("task").is_err());
}

#[test]
fn shared_helpers_do_not_force_exponential_inlining() {
    let mut src = String::from("kernel def f0(i:U32):U32\nreturn i\nend\n");
    for i in 0..20 {
        src.push_str(&format!(
            "kernel def f{}(i:U32):U32\nreturn f{i}(i)+f{i}(i+1)\nend\n",
            i + 1
        ));
    }
    src.push_str("kernel def main():U32\nreturn par_sum(4,f20)\nend");
    let code = cuda(&src).unwrap();
    assert!(code.contains("static __device__ __noinline__ StWord st_d12("));
    assert!(code.contains("static __device__ __noinline__ StWord st_d11("));
    assert!(code.len() < 100_000);
}

#[test]
fn empty_ranges_keep_initializers_and_laziness() {
    let code = cuda(
        "\
kernel def side(v:Mut(U32)):U32
  v[0] = v[0] + 1
  return v[0]
end
kernel def work(i:U32):U32
  v=buffer(1,1)
  empty=buffer(0,side(v))
  return select(i < len(empty),empty[0],v[0])
end
kernel def main():U32
  return par_sum(128,work)
end",
    )
    .unwrap();
    let start = code.find(" = st_d0(failure").unwrap();
    let checks = code[start..].split_once("static __global__").unwrap().0;
    assert_eq!(checks.matches(" = st_d0(").count(), 1);
    assert!(!checks.contains("j < 0u"));
    assert!(checks.find("if (failure != 0u)").unwrap() < checks.find("(void)t").unwrap());
    assert!(checks.find(" < t").unwrap() < checks.find("if (0u >=").unwrap());
}

#[test]
fn swaps_keep_all_owners_resident_unless_the_host_observes_one() {
    let source = "\
kernel def gen(i:U32):U32
  return i
end
kernel def step(i:U32, x:Array(U32)):U32
  return x[i] + 1
end
kernel def main():U32
  x = par_map(4097,gen)
  k = 0
  while k < 4
    y = par_map(4097,step,x)
    z = par_map(4097,step,y)
    swap(y,z)
    swap(x,y)
    k = k + 1
  end
  return par_sum(4097,step,x)
end";
    let device = cuda(source).unwrap();
    assert_eq!(device.matches(".exchange(").count(), 2);
    assert_eq!(device.matches("<true>(").count(), 4);
    assert!(device.contains("st_sum("));
    let host = cuda(&source.replace("k = k + 1", "k = k + 1 + z[0]")).unwrap();
    assert_eq!(host.matches(".exchange(").count(), 0);
    assert_eq!(host.matches("<true>(").count(), 1);
}

#[test]
fn resident_chain_stops_on_failed_producer_even_when_consumer_is_empty() {
    let unit = ROWS
        .replace("129,make", "128,make")
        .replace("129,at", "0,at");
    let code = cuda(&unit).unwrap();
    let release = code.find(".words.release()").unwrap();
    let start = code.find("static auto st_launch1(").unwrap();
    let producer = &code[start..release];
    assert!(
        producer.find("st_finish(flags)").unwrap() < producer.find("std::move(words)").unwrap()
    );
    assert!(code.contains("atomicMax(flags, failure)"));
}

#[test]
fn private_mutable_helpers_are_checked_at_each_access() {
    let src = cuda(
        "\
kernel def increment(v:Mut(U32), k:U32):Unit
  v[k] = v[k] + 1
end
kernel def task(i:U32):U32
  v=buffer(128, 0)
  increment(v,i)
  return v[i] / (i + 1)
end
kernel def main():U32
  return par_sum(129,task)
end",
    )
    .unwrap();
    assert!(src.contains("StWrite<StWord>"));
    assert!(src.matches("failure = 1u;").count() >= 3);
    assert!(src.contains("failure = 2u;"));
    assert!(src.contains("if (failure != 0u) return {};"));
    assert!(src.contains("st_sum("));
}
