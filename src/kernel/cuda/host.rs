//! Driver-only host for a single, trusted, native worker module.
//! The host statements and result layout are shared with legacy CUDA.
//! See proof/WorkerHost.lean.
use super::{
    array, body, bounded, dispatch, driver, fields, parameter, plan, residence, signature, tuples,
    ty, value_type, Module, Result, Ty,
};
use std::fmt::Write;

const MAX_IMAGE: usize = 32 * 1024 * 1024;

fn validate_image(bytes: &[u8]) -> Result<()> {
    if bytes.len() > MAX_IMAGE {
        return Err("embedded CUDA image exceeds 32 MiB".into());
    }
    let bad = "expected a native CUDA ELF image for sm_70 or newer";
    if bytes.len() < 64
        || !bytes.starts_with(b"\x7fELF\x02\x01\x01")
        || bytes[16..20] != [2, 0, 190, 0]
    {
        return Err(bad.into());
    }
    let arch = match (bytes[7], bytes[8]) {
        (51, 7) => bytes[48],
        (65, 8) => bytes[49],
        _ => return Err(bad.into()),
    };
    if arch < 70 {
        return Err(bad.into());
    }
    Ok(())
}

fn capture(args: &mut Vec<String>, path: &str, t: &Ty) -> Result<()> {
    match t {
        Ty::Tuple(items) => {
            for (i, item) in items.iter().enumerate() {
                capture(args, &format!("{path}.f{i}"), item)?;
            }
        }
        Ty::U32 | Ty::U64 | Ty::I32 | Ty::I64 | Ty::Bool | Ty::F32 | Ty::F64 => {
            args.push(format!("&{path}"))
        }
        _ => return Err("CUDA argument requires scalar fields".into()),
    }
    Ok(())
}

fn launch(out: &mut String, m: &Module, id: usize, storage: &plan::Storage) -> Result<()> {
    let f = &m.functions[id];
    let ret = ty(&f.ret, false)?;
    let width = match storage.row {
        Some(size) => size,
        None => fields(&f.ret)?,
    };
    let mut params = vec![String::from("bool Keep = false")];
    let mut host = vec![String::from("StWord n")];
    let slice = f.params.len() == 1 && f.ret == Ty::U32;
    if slice {
        host.push("StSlice destination = {}".into());
    }
    let mut args = vec![String::from("&n"), "&words.p".into(), "&flags.p".into()];
    let mut uploads = String::new();
    for (j, (_, t)) in f.params.iter().enumerate().skip(1) {
        if let Some(item) = array(t) {
            params.push(format!("class T{j}"));
            host.push(format!("const T{j}& p{j}"));
            let input = if let Ty::Array(inner) = item {
                if **inner != Ty::U32 {
                    return Err("CUDA requires unsigned word rows".into());
                }
                "StTable".to_owned()
            } else {
                format!("StInput<{}>", fields(item)?)
            };
            let _ = writeln!(uploads, "    {input} input{j}(p{j});");
            for attr in ["p", "n", "width", "planes"] {
                args.push(format!("&input{j}.view.{attr}"));
            }
        } else {
            host.push(format!("{} p{j}", parameter(t, false)?));
            capture(&mut args, &format!("p{j}"), t)?;
        }
    }
    for (j, (element, len)) in storage.external.iter().enumerate() {
        let size = fields(element)? * len;
        let _ = writeln!(uploads, "    StStorage<StWord> pool{j}({size}ull * n);");
        args.push(format!("&pool{j}.p"));
    }
    let _ = writeln!(
        out,
        "template<{}> static auto st_launch{id}({}) {{",
        params.join(", "),
        host.join(", ")
    );
    let empty = if slice {
        "(destination.length, destination.fill)"
    } else {
        "{}"
    };
    let _ = writeln!(out, "    if (!n) {{\n        if constexpr (Keep) return StHeld{{StStorage<StWord>(0), 0u, {width}u}};\n        else return std::vector<{ret}>{empty};\n    }}");
    if storage.words > 0 {
        let _ = writeln!(
            out,
            "    if ({}ull * n > 268435456ull) throw std::runtime_error(\"CUDA workspace exceeds 1 GiB\");",
            storage.words
        );
    }
    let _ = writeln!(
        out,
        "    const unsigned blocks = st_driver.grid(n);\n    static const CUfunction kernel = st_driver.kernel(\"st_worker_{id}\");\n    StStorage<StWord> words({width}ull * n), flags(1);\n    st_driver.clear(flags.p);"
    );
    out.push_str(&uploads);
    let _ = writeln!(
        out,
        "    void *args[] = {{{}}};\n    st_driver.launch(kernel, blocks, args);\n    st_finish(flags);",
        args.join(", ")
    );
    if slice {
        out.push_str("    if constexpr (!Keep) { if (destination.active) return destination.receive(words, n); }\n");
    }
    dispatch::decode(out, &f.ret, storage, width)
}

impl Module {
    /// Emit a C++17 host using the CUDA Driver API. Pass only a trusted
    /// native object assembled from this module's matching worker PTX,
    /// including its reduction entry. Header validation cannot establish
    /// that a binary implements the selected source.
    pub fn gpu_host(&self, entry: &str, cubin: &[u8]) -> Result<String> {
        let id = self.gpu_entry(entry)?;
        self.device_trees().gpu_host_lowered(id, cubin)
    }

    fn gpu_host_lowered(&self, id: usize, cubin: &[u8]) -> Result<String> {
        validate_image(cubin)?;
        let f = &self.functions[id];
        let mut plan = plan::build(self, id)?;
        for &i in &plan.host {
            plan.storage[i].resident = residence::direct(&self.functions[i]);
        }
        let mut out = self.worker_runtime(include_str!("host.cuh"), &plan)?;
        let (_, arithmetic) = include_str!("runtime.cuh")
            .split_once("// Shared binary32 operations")
            .ok_or("missing CUDA binary32 host operations")?;
        out.push_str("\n#define ST_INLINE inline\n");
        out.push_str(arithmetic);
        if self.has_u64 {
            out.push_str(include_str!("wide.cuh"));
            out.push_str(include_str!("host64.cuh"));
        }
        if self.has_signed {
            out.push_str(include_str!("signed.cuh"));
        }
        out.push('\n');
        // Uploaded tuples use the same consecutive 32-bit words as PTX,
        // including when a double follows a single word.
        out.push_str("#pragma pack(push, 4)\n");
        tuples(&mut out);
        out.push_str("#pragma pack(pop)\n");
        for &i in &plan.host {
            let _ = writeln!(
                out,
                "{};",
                signature(&self.functions[i], i, false, &plan.storage[i])?
            );
            bounded(&out)?;
        }
        for &i in &plan.workers {
            launch(&mut out, self, i, &plan.storage[i])?;
            bounded(&out)?;
        }
        let start = out.len();
        let mut host = |ranges| {
            out.truncate(start);
            for &i in &plan.host {
                body::emit_direct(&mut out, self, i, &plan.storage[i], ranges)?;
            }
            let ret = value_type(&f.ret)?;
            let _ = writeln!(out, "static {ret} st_entry() {{\n    StSession session;\n    const {ret} result = st_h{id}();\n    session.finish();\n    return result;\n}}");
            driver(&mut out, &f.ret);
            bounded(&out)
        };
        // A guard duplicates a small loop. Preserve the original path
        // if extra source would exceed the translation unit budget.
        host(true).or_else(|_| host(false))?;

        // Bound source and binary independently. Serialize numeric bytes
        // only and keep physical C++ lines short even for large objects.
        out.push_str("\nstatic const void *st_native_image() {\n    alignas(16) static constexpr unsigned char image[] = {\n");
        out.reserve(cubin.len() * 5);
        for row in cubin.chunks(32) {
            for &b in row {
                let _ = write!(out, "{b},");
            }
            out.push('\n');
        }
        out.push_str("    };\n    return image;\n}\n");
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::parse;

    fn header() -> [u8; 64] {
        let mut bytes = [0u8; 64];
        bytes[..9].copy_from_slice(b"\x7fELF\x02\x01\x01\x33\x07");
        bytes[16..20].copy_from_slice(&[2, 0, 190, 0]);
        bytes[48] = 75;
        bytes
    }

    fn module(src: &str) -> Module {
        parse(&[("worker.sator", src)]).unwrap()
    }

    const SLICE: &str = "\
kernel def term(i:U32):U32
  return i * 13 + 7
end
kernel def main():U32
  n = 257
  mapped = par_map(n, term)
  dst = buffer(n * 2 + 2, 303)
  for i in 0...n
    dst[n + i] = mapped[i]
  end
  return dst[0] + dst[n] + dst[len(dst) - 1]
end";

    #[test]
    fn direct_slice_keeps_host_checks_and_unchanged_device_abi() {
        for offset in ["n + i", "i + n", "i", "i + 4", "4294967295 + i"] {
            let m = module(&SLICE.replace("n + i", offset));
            let source = m.gpu_host("main", &header()).unwrap();
            assert!(source.contains(", StSlice{"), "{offset}");
            assert!(!source.contains(", end_v"));
            assert!(source.contains("void *args[] = {&n, &words.p, &flags.p};"));
            let launch = source.split_once("static auto st_launch0(").unwrap().1;
            assert!(
                launch.find("st_finish(flags);").unwrap()
                    < launch.find("destination.receive").unwrap()
            );
            assert!(
                launch.find("destination.length, destination.fill").unwrap()
                    < launch.find("st_driver.grid(n)").unwrap()
            );
            assert!(!m.cuda("main").unwrap().contains("StSlice"));
        }
    }

    #[test]
    fn reject_partial_or_effectful_slice_copy() {
        for (find, replace) in [
            ("n + i", "i + i"),
            ("n + i", "term(n) + i"),
            ("n + i", "n - i"),
            ("n * 2 + 2", "n / n"),
            ("n * 2 + 2", "len(mapped) + n"),
            ("303", "term(n)"),
            ("i in 0...n", "i in 1...n"),
            ("i in 0...n", "i in 0...256"),
            ("mapped[i]", "mapped[n-i]"),
            ("mapped[i]", "mapped[i] + 1"),
            ("mapped[i]", "mapped[i]\n    dst[0] = n"),
            ("return dst[0]", "return mapped[0] + dst[0]"),
            ("return dst[0]", "swap(dst,mapped)\n  return dst[0]"),
        ] {
            let m = module(&SLICE.replace(find, replace));
            let source = m.gpu_host("main", &header()).unwrap();
            assert!(!source.contains(", StSlice{"), "{replace}");
        }
    }

    const RANGE: &str = "\
kernel def term(i:U32):U32
  return i * 3
end
kernel def main():U32
  n = 64
  values = par_map(130, term)
  for i in 0...n
    j = n - i
    z = term(values[2 * j] + values[j * 2 + 1])
    values[j] = z + values[i]
  end
  return values[1]
end";

    #[test]
    fn one_host_guard_preserves_a_checked_fallback_and_source_order() {
        let m = module(RANGE);
        let src = m.gpu_host("main", &header()).unwrap();
        let (_, tail) = src.split_once("if (static_cast<size_t>(").unwrap();
        let (fast, slow) = tail.split_once("} else {").unwrap();
        assert!(fast.contains(" * 2u + 1u < "));
        assert!(!fast.contains(".at("));
        assert_eq!(fast.matches("[v").count() + fast.matches("[t").count(), 4);
        assert!(fast.contains("st_h0("));
        assert!(slow.matches(".at(").count() >= 4);
        assert!(slow.contains("st_h0("));
        assert!(!m.cuda("main").unwrap().contains("if (static_cast<size_t>("));
    }

    #[test]
    fn affine_range_excludes_changed_scalars_or_storage_and_unknown_indices() {
        for (find, replace) in [
            ("0...n", "1...n"),
            ("0...n", "0...term(n)"),
            ("n - i", "i - n"),
            ("n - i", "n + i"),
            ("values[j] =", "j = 4\n    values[j] ="),
            ("values[j] =", "n = 3\n    values[j] ="),
            ("values[j] =", "values = buffer(2,0)\n    values[j] ="),
            (
                "values[j] =",
                "if i == 2\n      break\n    end\n    values[j] =",
            ),
            ("values[2 * j]", "values[2 * j + i]"),
            ("values[2 * j]", "values[term(j)]"),
            ("values[2 * j]", "values[values[j]]"),
            ("values[i]", "len(values)"),
        ] {
            let src = module(&RANGE.replace(find, replace))
                .gpu_host("main", &header())
                .unwrap();
            assert!(!src.contains("if (static_cast<size_t>("), "{replace}");
        }
    }

    const TUPLE: &str = "\
kernel def produce(i:U32, a:Array(Tuple(U32,F32,Bool)), x:Tuple(U32,Tuple(F32,Bool))):Tuple(U32,F32,Bool)
  return pack(i + a[0].0, x.1.0, x.1.1)
end
kernel def consume(i:U32, a:Array(Tuple(U32,F32,Bool))):U32
  return a[i].0
end
kernel def main():U32
  a = buffer(2,pack(2, -0.0, true))
  x = par_map(4097,produce,a,pack(17,pack(as_float(0x7fa00001),false)))
  t = par_sum(4097,consume,x)
  return t + par_sum(129,consume,x)
end";

    #[test]
    fn one_native_image_keeps_plane_views_and_flattened_arguments() {
        let m = module(TUPLE);
        let src = m.gpu_host("main", &header()).unwrap();
        assert_eq!(src.matches(".packed()").count(), 2);
        assert!(src.contains("&input1.view.p, &input1.view.n, &input1.view.width, &input1.view.planes, &p2.f0, &p2.f1.f0, &p2.f1.f1"));
        assert_eq!(src.matches("cuModuleLoadData(").count(), 1);
        assert_eq!(src.matches("unsigned char image[]").count(), 1);
        assert!(src.contains("st_worker_0") && src.contains("st_worker_1"));
        assert!(!src.contains("<<<") && !src.contains("cuda_runtime.h"));
        assert!(!src.contains("__global__") && !src.contains(".version 7.0"));
        assert!(m.gpu_host("produce", &header()).is_err());
        assert!(m.gpu_host("main", &header()[..63]).is_err());
        let mut bad = header();
        bad[48] = 65;
        assert!(m.gpu_host("main", &bad).is_err());
        bad[7..9].copy_from_slice(&[65, 8]);
        bad[49] = 90;
        assert!(m.gpu_host("main", &bad).is_ok());
    }

    #[test]
    fn pool_extents_are_words_and_zero_work_precedes_setup() {
        let src = module(
            "kernel def work(i:U32):U32
  a = buffer(8192,pack(i,1))
  return a[0].0
end
kernel def main():U32
  return par_sum(0,work)
end",
        )
        .gpu_host("main", &header())
        .unwrap();
        assert!(src.contains("16384ull * n > 268435456ull"));
        assert!(src.contains("pool0(16384ull * n);"));
        assert!(src.contains("&n, &words.p, &flags.p, &pool0.p"));
        let launch = src.split_once("static auto st_launch0(").unwrap().1;
        assert!(launch.find("if (!n)").unwrap() < launch.find("st_driver.grid(n)").unwrap());
        assert!(
            launch.find("st_finish(flags);").unwrap()
                < launch.find("return words.download();").unwrap()
        );
    }

    #[cfg(all(target_os = "linux", target_pointer_width = "64"))]
    #[test]
    fn driver_abi_keeps_order_and_suppresses_answers_on_failure() {
        let total = |n: u32| n * (n - 1) / 2 + 2 * n;
        let src = module(TUPLE).gpu_host("main", &header()).unwrap();
        check_mock(&src, total(4097) + total(129), 30, false);
    }

    #[cfg(all(target_os = "linux", target_pointer_width = "64"))]
    #[test]
    fn slice_failures_release_the_original_owners_before_publication() {
        // Exercise a device bound without changing this fixture's launch ABI.
        let checked = SLICE.replace(
            "term(i:U32):U32\n  return i * 13 + 7",
            "term(i:U32):Fin(i+8192)\n  return (i * 13 + 7) % (i+8192)",
        );
        let src = module(&checked).gpu_host("main", &header()).unwrap();
        assert!(src.contains("device dimension overflow"));
        check_mock(&src, 613, 15, true);
    }

    #[cfg(all(target_os = "linux", target_pointer_width = "64"))]
    fn check_mock(source: &str, answer: u32, lower_bound: i32, slice: bool) {
        use std::fs;
        use std::process::Command;
        use std::time::{SystemTime, UNIX_EPOCH};
        struct Directory(std::path::PathBuf);
        impl Drop for Directory {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }

        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("sator-worker-{}-{nonce}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let dir = Directory(dir);
        let src = if slice {
            source.replace("dst.assign(length, fill);", "if (fail == -3) throw std::bad_alloc();\n                dst.assign(length, fill);")
        } else {
            source.to_owned()
        };
        let mock = if slice {
            format!("#define SLICE_ABI\n{MOCK}")
        } else {
            MOCK.to_owned()
        };
        fs::write(
            dir.0.join("test.cc"),
            src.replace("#include <cuda.h>", &mock),
        )
        .unwrap();
        let cc = Command::new("c++")
            .args([
                "-std=c++17",
                "-O3",
                "-fno-fast-math",
                "-ffp-contract=off",
                "-Wall",
                "-Wextra",
                "-Werror",
                "test.cc",
                "-o",
                "test",
            ])
            .current_dir(&dir.0)
            .output()
            .unwrap();
        assert!(
            cc.status.success(),
            "{}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let run = |fail: i32| {
            Command::new(dir.0.join("test"))
                .env("ST_MOCK_FAIL", fail.to_string())
                .output()
                .unwrap()
        };
        let ok = run(0);
        assert!(
            ok.status.success(),
            "{}",
            String::from_utf8_lossy(&ok.stderr)
        );
        assert_eq!(ok.stdout, format!("{answer}\n").as_bytes());
        if slice {
            let fallback = run(-3);
            assert!(fallback.status.success());
            assert_eq!(fallback.stdout, ok.stdout);
        }
        let steps = String::from_utf8(ok.stderr)
            .unwrap()
            .trim()
            .parse::<i32>()
            .unwrap();
        assert!(steps > lower_bound);
        for fail in -4..=steps {
            if fail == 0 || fail == -3 || fail == -4 && !slice {
                continue;
            }
            let output = run(fail);
            assert!(output.stdout.is_empty(), "answered on step {fail}");
            assert_eq!(
                output.status.code(),
                Some(1),
                "failure {fail}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            let err = String::from_utf8(output.stderr).unwrap();
            match fail {
                -1 => assert!(err.contains("array index out of range")),
                -2 => assert!(err.contains("division by zero")),
                -4 => assert!(err.contains("dimension overflow")),
                _ => assert!(err.contains("mock driver error")),
            }
        }
    }

    // Only a dispatch harness. The mock compares exact captured words and
    // places deterministic sample results in the ABI's device planes.
    #[cfg(all(target_os = "linux", target_pointer_width = "64"))]
    const MOCK: &str = r#"
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using CUdevice = int;
using CUdeviceptr = uint64_t;
using CUresult = int;
using CUfunction = const char *;
using CUmodule = void *;
using CUcontext = void *;
enum { CUDA_SUCCESS, CUDA_ERROR_INVALID_CONTEXT, CU_DEVICE_ATTRIBUTE_MAX_THREADS_PER_BLOCK,
       CU_DEVICE_ATTRIBUTE_MAX_BLOCK_DIM_X, CU_DEVICE_ATTRIBUTE_MAX_GRID_DIM_X,
       CU_DEVICE_ATTRIBUTE_WARP_SIZE };
static const int fail = std::atoi(std::getenv("ST_MOCK_FAIL"));
static int step, live, opened, stages, lookups, next_buffer, downloads;
static bool direct_slice;
static bool pending;
static std::vector<uint32_t> buf[16];
static unsigned char ctx, module;
struct Audit {
    ~Audit() {
        assert(!pending && !live);
        for (const auto& v : buf) assert(v.empty());
        if (!fail) {
            assert(opened == 1);
            if (direct_slice) assert(stages == 1 && lookups == 1 && downloads == 1);
            else assert(stages == 4 && lookups == 3);
            std::fprintf(stderr, "%d\n", step);
        }
    }
};
static Audit audit;
static int check() { return ++step == fail ? 99 : 0; }
static int cuGetErrorString(int, const char **msg) { *msg = "mock driver error"; return 0; }
static int cuInit(unsigned n) { assert(!n); ++opened; return check(); }
static int cuDeviceGet(int *d, int i) { assert(!i); *d = 7; return check(); }
static int cuDevicePrimaryCtxRetain(void **p, int d) {
    assert(!live && d == 7);
    if (check()) return 99;
    ++live; *p = &ctx; return 0;
}
static int cuCtxPushCurrent(void *p) {
    assert(live == 1 && p == &ctx);
    if (check()) return 99;
    ++live; return 0;
}
static int cuDeviceGetAttribute(int *v, int attr, int d) {
    assert(live == 2 && d == 7);
    *v = attr == CU_DEVICE_ATTRIBUTE_WARP_SIZE ? 32 : 1024;
    return check();
}
static int cuModuleLoadData(void **m, const void *p) {
    assert(live == 2 && !std::memcmp(p,"\x7f""ELF",4) && !((uintptr_t)p%16));
    if (check()) return 99;
    *m = &module; ++live; return 0;
}
static int cuModuleGetFunction(CUfunction *k, void *m, const char *name) {
    assert(live == 3 && m == &module);
    ++lookups;
    assert(!std::strcmp(name,"st_worker_0") || !std::strcmp(name,"st_worker_1") ||
           !std::strcmp(name,"st_reduce"));
    *k = name;
    return check();
}
static int cuMemAlloc(CUdeviceptr *p, size_t n) {
    assert(n && n % 4 == 0 && next_buffer < 15);
    if (check()) return 99;
    *p = ++next_buffer;
    buf[*p].resize(n/4,42);
    return 0;
}
static int cuMemsetD32(CUdeviceptr p, uint32_t v, size_t n) {
    assert(n == 1 && !v && buf[p].size() == 1);
    pending = true; buf[p][0] = v; return check();
}
static int cuMemcpyHtoD(CUdeviceptr p, const void *src, size_t n) {
    assert(buf[p].size() * 4 == n && n == 24);
    pending = true;
    std::memcpy(buf[p].data(),src,n);
    return check();
}
static int cuMemcpyDtoH(void *dst, CUdeviceptr p, size_t n) {
    assert(buf[p].size() * 4 == n && (n == 4 || n == 129*4 || n == 257*4));
    if (n == 257*4) {
        assert(direct_slice && !pending && fail != -1 && fail != -2 && fail != -4);
        assert(++downloads == 1);
    }
    if (check()) return 99;
    std::memcpy(dst,buf[p].data(),n);
    pending = false;
    return 0;
}
static int cuStreamSynchronize(void *s) { assert(!s); pending = false; return check(); }
static int cuMemFree(CUdeviceptr p) {
    assert(!pending && !buf[p].empty());
    buf[p].clear();
    return check();
}
static int cuLaunchKernel(CUfunction k, unsigned gx, unsigned gy, unsigned gz, unsigned bx, unsigned by,
                           unsigned bz, unsigned shared, void *s, void **args, void **extra) {
    assert(gy == 1 && gz == 1 && bx == 128 && by == 1 && bz == 1 && !shared && !s && !extra);
    auto word = [&](int i) { uint32_t x; std::memcpy(&x,args[i],4); return x; };
    auto ptr = [&](int i) { return *static_cast<CUdeviceptr *>(args[i]); };
    pending = true;
    if (check()) return 99;
    ++stages;
    if (!std::strcmp(k,"st_reduce")) {
        assert(stages == 3 && word(1) == 4097 && gx == 33);
        auto& total = buf[ptr(2)][0];
        assert(!total);
        for (auto x : buf[ptr(0)]) total += x;
        return 0;
    }
    const uint32_t n = word(0);
    auto& out = buf[ptr(1)];
    auto& status = buf[ptr(2)][0];
#ifdef SLICE_ABI
    direct_slice = true;
    assert(stages == 1 && n == 257 && !status && gx == 3 && out.size() == n);
    for (unsigned i = 0; i < n; ++i) out[i] = i * 13 + 7;
    if (fail == -1 || fail == -2) status = static_cast<uint32_t>(-fail);
    if (fail == -4) status = 3u;
#else
    auto& input = buf[ptr(3)];
    assert(!status && word(5) == 3 && gx == (n+127)/128);
    if (!std::strcmp(k,"st_worker_0")) {
        assert(stages == 1 && n == 4097 && out.size() == 3*n);
        assert(word(4) == 2 && !word(6));
        assert(word(7) == 17 && word(8) == 0x7fa00001u && !word(9));
        assert(input[0] == 2 && input[1] == 0x80000000u && input[2] == 1);
        for (unsigned i = 0; i < n; ++i) out[i] = i + 2;
        if (fail < 0) status = static_cast<uint32_t>(-fail);
    } else {
        assert(!std::strcmp(k,"st_worker_1") && (stages == 2 || stages == 4) && n == (stages == 2 ? 4097u : 129u));
        assert(input.size() == 3*4097 && word(4) == 4097 && word(6) == 1 && out.size() == n);
        for (unsigned i = 0; i < n; ++i) out[i] = input[i];
    }
#endif
    return 0;
}
static int cuModuleUnload(void *m) { assert(live == 3 && m == &module); --live; return check(); }
static int cuCtxPopCurrent(void **p) { assert(live == 2); *p = &ctx; --live; return check(); }
static int cuDevicePrimaryCtxRelease(int d) { assert(live == 1 && d == 7); --live; return check(); }
"#;
}
