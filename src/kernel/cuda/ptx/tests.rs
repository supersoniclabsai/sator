use super::*;
use crate::kernel::parse;

fn emit(methods: &str) -> Result<String> {
    parse(&[("test", methods)])?.ptx("main")
}

#[test]
fn guarded_lazy_operators_and_strict_float_arithmetic() {
    let code = emit(
        "kernel def f(i:U32):U32
  x = as_float(i)
  return select(i == 0, 0, 17 / i) + bits(max(x, sqrt(x * x + 0.01))) + word(1.0 / x)
end
kernel def main():U32
  return par_sum(19,f)
end",
    )
    .unwrap();
    assert!(code.contains(".entry st_worker_0"));
    assert!(code.find("bra ZERO_DIVISOR;").unwrap() < code.find("div.u32").unwrap());
    for op in [
        "setp.nan.f32",
        "div.rn.f32",
        "sqrt.rn.f32",
        "add.rn.f32",
        "mul.rn.f32",
        "red.global.max.u32",
        "cvt.rzi.u32.f32",
        "red.global.add.u32",
        "shfl.sync.down.b32",
    ] {
        assert!(code.contains(op), "{op}");
    }
    assert!(!code.contains("fma."));
}

#[test]
fn hidden_invalid_access_and_private_rows() {
    let src = "kernel def fill(a:Mut(U32), i:U32):Unit
  a[1] = i
end
kernel def row(i:U32):Array(U32)
  a = buffer(2, 0)
  fill(a, i)
  return a
end
kernel def use_row(i:U32, a:Array(Array(U32))):U32
  return a[i][1]
end
kernel def main():U32
  a = par_map(11,row)
  return par_sum(11,use_row,a)
end";
    let p = emit(src).unwrap();
    assert_eq!(p.matches(".visible .entry st_worker_").count(), 2);
    assert!(p.contains("private_memory[8]"));
    assert!(p.contains("st.local.u32"));
    assert!(!p.contains("cvta.local"));
    assert!(p.matches("bra INVALID_INDEX;").count() >= 4);
    assert!(!p.contains("call."));
    assert_eq!(emit(src).unwrap(), p);
}

#[test]
fn private_alignment_and_external_workspace() {
    let s = "kernel def f(i:U32):U32\n a=buffer(7, i)\n b=buffer(5,i)\n swap(a,b)\n return a[i]\nend\nkernel def main():U32\n return par_sum(5,f)\nend";
    let p = emit(s).unwrap();
    assert_eq!(p.matches("st.local.v4.u32").count(), 1);
    assert!(p.contains("ld.local.u32"));
    let mixed = emit(&s.replace("buffer(5,i)", "buffer(9000,i)")).unwrap();
    assert!(mixed.contains("cvta.local.u64"));
    assert!(mixed.contains("ld.u32"));
    assert!(!mixed.contains("ld.local.u32"));
}

#[test]
fn independent_updates_preload_only_distinct_private_slots() {
    let compile = |updates: &str| {
        emit(&format!(
            "kernel def f(i:U32):U32
  a=buffer(16, 0)
  k=i&3
  a[k]=a[k]+1
  {updates}
  return a[k]
end
kernel def main():U32
  return par_sum(127,f)
end"
        ))
        .unwrap()
    };
    let output = compile("a[k+8]=a[k+8]+i\n  a[k+4]=a[k+4]+5");
    let loads = output
        .match_indices("ld.local.u32")
        .map(|(p, _)| p)
        .collect::<Vec<_>>();
    assert_eq!(loads.len(), 4);
    assert!(loads[2] < output.find("st.local.u32").unwrap());
    assert_eq!(output.matches("bra INVALID_INDEX;").count(), 3);
    for stmt in [
        "a[k]=a[k]+1",
        "a[k+8]=a[k]+i",
        "a[k+4]=a[k+4]+a[k]",
        "a[i+4]=a[i+4]+i",
        "a[k+65536]=a[k+65536]+i",
        "a[k+1]=a[k+1]+(1/i)",
    ] {
        let output = compile(stmt);
        let seen = output.split_once("st.local.u32").unwrap().0;
        assert_eq!(seen.matches("ld.local.u32").count(), 1, "{stmt}");
    }
}

#[test]
fn large_aligned_fill_covers_tail_without_unrolling() {
    let p = emit("kernel def f(i:U32):U32\n a=buffer(1027,i)\n return a[1026]\nend\nkernel def main():U32\n return par_sum(10,f)\nend").unwrap();
    assert!(p.contains(".pragma \"nounroll\";"));
    assert_eq!(p.matches("st.local.v4.u32").count(), 1);
    assert_eq!(p.matches("st.local.u32").count(), 3);
    assert!(p.contains("+4104]"));
}

fn private_worker(body: &str) -> String {
    emit(&format!(
        "kernel def f(i:U32):U32\n{body}\nend\nkernel def main():U32\n return par_sum(129,f)\nend"
    ))
    .unwrap()
}

#[test]
fn compact_bits_multiple_buffers_and_non_multiple_lengths() {
    let p = private_worker(
        "a = buffer(257, 1)
         b = buffer(511, 0)
         a[0] = 0
         a[31] = 0
         a[31] = 1
         a[32] = select(i == 0, 0, 1)
         b[510] = 1
         return len(a) + len(b) + a[0] + a[31] + a[32] + a[256] + b[510]",
    );
    assert!(p.contains(".shared .align 16 .b32 packed_bits[3200]"));
    assert!(p.contains(".reqntid 128, 1, 1"));
    assert!(p.contains(", 4608;")); // 9 complete groups reserved before b
    assert_eq!(p.matches("bfi.b32").count(), 5);
    assert_eq!(p.matches("bfe.u32").count(), 5);
    assert_eq!(p.matches("st.shared.u32").count(), 25 + 5 + 1); // Includes reduction.
    assert_eq!(p.matches("bra INVALID_INDEX;").count(), 10);
    assert!(!p.contains("private_memory"));
    assert!(p.contains("neg.s32"));
    assert!(p.contains(", 257;"));
    assert!(p.contains(", 511;"));
}

#[test]
fn compact_budget_and_full_width_guard_before_any_load() {
    let p = private_worker(
        "a = buffer(1024,0)
         b = buffer(257,65535)
         c = buffer(256,1)
         b[256] = 65534
         return a[4294967295] + b[256] + c[255]",
    );
    assert!(p.contains("packed_bits[4096]"));
    assert!(p.contains("private_memory[1028]")); // 129 + 128 words.
    assert_eq!(p.matches("ld.local.u16").count(), 2);
    assert_eq!(p.matches("st.local.u16").count(), 1);
    let part = p.split_once(", 4294967295;").unwrap().1;
    assert!(part.find("bra INVALID_INDEX;").unwrap() < part.find("shr.u32").unwrap());
    assert!(part.find("ld.shared.u32").unwrap() < part.find("bfe.u32").unwrap());
    assert!(part.contains("red.global.max.u32 [%status], 1;"));
}

#[test]
fn compact_inlined_writes_must_all_fit() {
    let template = "kernel def set(a:Mut(U32), b:Mut(U32), k:U32):Unit
           a[k] = 1
           b[5] = k
         end
         kernel def f(i:U32):U32
           x = buffer(257,0)
           y = buffer(257,0)
           set(x,y,i)
           return x[i] + y[5]
         end
         kernel def main():U32
           return par_sum(257,f)
         end";
    let p = emit(template).unwrap();
    assert!(p.contains("packed_bits[1152]"));
    assert!(p.contains("st.local.u16"));
    assert!(p.contains("ld.local.u16"));
    for stmt in [
        "k = 70000\n b[5] = k",
        "if k < 7\n k = 65536\n end\n b[5] = k",
        "b[5] = select(k==0,70000,k)",
        "b[5] = k + 1",
    ] {
        let p = emit(&template.replace("b[5] = k", stmt)).unwrap();
        assert!(p.contains("packed_bits[1152]"));
        assert!(!p.contains("local.u16"));
        assert!(p.contains("st.local.u32"));
    }
    let p = emit(&template.replace("set(x,y,i)", "set(x,y,i)\n set(y,x,i)")).unwrap();
    assert!(!p.contains("packed_bits"));
    assert_eq!(p.matches("st.local.u16").count(), 4);
}

#[test]
fn no_compaction_for_swaps_external_scratch_rows_or_grouped_updates() {
    for code in [
        "a=buffer(512,1)\n b=buffer(511,0)\n swap(a,b)\n return a[i]",
        "a=buffer(512,1)\n b=buffer(8193,0)\n return a[i] + b[i]",
        "a=buffer(512,1)\n a[i]=a[i]+1\n a[i+1]=a[i+1]+1\n return a[i]",
        "a=buffer(512,0)\n if i==7\n a[i]=65536\n end\n return a[i]",
        "a=buffer(255,1)\n return a[i]",
    ] {
        let p = private_worker(code);
        assert!(!p.contains("packed_bits"), "{code}");
        assert!(!p.contains("local.u16"), "{code}");
    }
    let p = emit("kernel def row(i:U32):Array(U32)\n a=buffer(256,1)\n return a\nend\nkernel def main():U32\n x=par_map(2,row)\n return x[0][0]\nend").unwrap();
    assert!(!p.contains("packed_bits"));
    assert!(p.contains("ld.local.u32"));
}

#[test]
fn no_device_recursion_unsafe_rebinding_or_float_remainder() {
    for body in [
        "return f(i)",
        "a=buffer(i,0)\nreturn a[0]",
        "return bits(float(i) % 2.0)",
        "a=buffer(2,1)\nif i==1\n b=buffer(3,0)\n swap(a,b)\nend\nreturn a[0]",
        "return par_sum(1,f)",
    ] {
        let s=format!("kernel def f(i:U32):U32\n{body}\nend\nkernel def main():U32\nreturn par_sum(17,f)\nend");
        assert!(emit(&s).is_err(), "{body}");
    }
}
