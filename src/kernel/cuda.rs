//! Standalone CUDA translation of checked parallel kernels. The host owns
//! all shared storage. Device functions have numeric identities and receive
//! only value parameters or views with checked indices. See KernelCuda.lean.

use super::dependent::{Bound, Size};
use super::{Expr, Function, Module, Node, Result, Stmt, Ty};
use std::collections::BTreeSet;
use std::fmt::Write;

mod body;
mod dispatch;
mod host;
mod plan;
mod ptx;
mod residence;
#[cfg(test)]
mod tests;

const SOURCE_LIMIT: usize = 16 * 1024 * 1024;
const PRIVATE_WORDS: usize = 8192;

fn bounded(out: &str) -> Result<()> {
    if out.len() > SOURCE_LIMIT {
        Err("CUDA translation unit exceeds 16 MiB".into())
    } else {
        Ok(())
    }
}

fn value_type(ty: &Ty) -> Result<String> {
    Ok(match ty {
        // A Boolean is stored in a word to avoid the host packed-bit vector.
        Ty::U32 | Ty::I32 | Ty::Bool => "StWord".into(),
        Ty::U64 | Ty::I64 => "uint64_t".into(),
        Ty::F32 => "float".into(),
        Ty::F64 => "double".into(),
        Ty::Tuple(fields) => {
            let names = fields.iter().map(value_type).collect::<Result<Vec<_>>>()?;
            format!("StTuple{}<{}>", fields.len(), names.join(","))
        }
        _ => return Err("CUDA requires flat arrays of scalar or tuple values".into()),
    })
}

fn array(ty: &Ty) -> Option<&Ty> {
    match ty {
        Ty::Array(element) | Ty::Mut(element) => Some(element),
        _ => None,
    }
}

fn fields(ty: &Ty) -> Result<usize> {
    match ty {
        Ty::U32 | Ty::I32 | Ty::Bool | Ty::F32 => Ok(1),
        Ty::U64 | Ty::I64 | Ty::F64 => Ok(2),
        Ty::Tuple(ts) => ts.iter().map(fields).sum(),
        _ => Err("CUDA workers return a scalar or tuple of scalar fields".into()),
    }
}

// Natural CUDA C++ tuple layout can add padding between fields and at
// the end. Charge that stride before choosing private or external storage.
// The PTX ABI remains densely packed and may consume fewer words.
fn storage_words(ty: &Ty) -> Result<usize> {
    fn layout(t: &Ty) -> Result<(usize, usize)> {
        if let Ty::Tuple(parts) = t {
            let (mut end, mut align) = (0usize, 1usize);
            for part in parts {
                let (size, a) = layout(part)?;
                end = end.next_multiple_of(a) + size;
                align = align.max(a);
            }
            Ok((end.next_multiple_of(align), align))
        } else {
            let n = fields(t)?;
            Ok((n, n))
        }
    }
    Ok(layout(ty)?.0)
}

fn ty(t: &Ty, device: bool) -> Result<String> {
    if let Some(element) = array(t) {
        if matches!(element,Ty::Array(inner) if **inner==Ty::U32) {
            return match (device, t) {
                (false, _) => Ok("std::vector<std::vector<StWord>>".into()),
                (true, Ty::Array(_)) => Ok("StRows".into()),
                _ => Err("CUDA cannot borrow mutable rows".into()),
            };
        }
        let container = if !device {
            "std::vector"
        } else if matches!(t, Ty::Mut(_)) {
            "StWrite"
        } else {
            "StRead"
        };
        Ok(format!("{container}<{}>", value_type(element)?))
    } else if t == &Ty::Unit {
        Ok("void".into())
    } else {
        value_type(t)
    }
}

fn parameter(t: &Ty, device: bool) -> Result<String> {
    let s = ty(t, device)?;
    Ok(match (t, device) {
        (Ty::Mut(_), false) => format!("{s}&"),
        (Ty::Array(_), false) => format!("const {s}&"),
        _ => s,
    })
}

fn signature(
    method: &Function,
    id: usize,
    device: bool,
    storage: &plan::Storage,
) -> Result<String> {
    let mut args = Vec::new();
    if device {
        args.push("StWord& failure".to_string());
    }
    for (i, (_, t)) in method.params.iter().enumerate() {
        args.push(format!("{} v{i}", parameter(t, device)?));
    }
    if device {
        for (i, (element, _)) in storage.external.iter().enumerate() {
            args.push(format!("{}* pool{i}", value_type(element)?));
        }
    }
    let qualifier = if device && storage.outline {
        "static __device__ __noinline__"
    } else if device {
        "static __device__ __forceinline__"
    } else {
        "static"
    };
    let role = if device { "d" } else { "h" };
    let ret = match (device, storage.row) {
        (true, Some(_)) => {
            args.extend([
                "StWord* output".into(),
                "StWord lanes".into(),
                "StWord lane".into(),
            ]);
            "void".into()
        }
        _ => ty(&method.ret, device)?,
    };
    Ok(format!(
        "{qualifier} {ret} st_{role}{id}({})",
        args.join(", ")
    ))
}

fn tuples(out: &mut String) {
    for size in 2..=12 {
        let names = (0..size)
            .map(|i| format!("class T{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(out, "template<{names}> struct StTuple{size} {{");
        for i in 0..size {
            let _ = writeln!(out, "    T{i} f{i};");
        }
        out.push_str("};\n");
    }
}

// Only arithmetic in a contract adds a runtime obligation. The typed
// argument and result proofs survive erasure of Fin, Vec and Sigma.
fn dimensions(f: &Function) -> impl Iterator<Item = &Size> {
    f.signature
        .params
        .iter()
        .chain([&f.signature.result])
        .filter_map(|bound| match bound {
            Some(Bound::Dimension(size @ (Size::Add(..) | Size::Mul(..)))) => Some(size),
            _ => None,
        })
}

impl Module {
    // Both hosts read the same status word before using any output plane.
    // Preserve the original runtime for plans with no new device failures.
    fn worker_runtime(&self, template: &str, plan: &plan::Plan) -> Result<String> {
        let mut out = template.to_owned();
        if plan
            .device
            .iter()
            .any(|&id| self.functions[id].signature.computed())
        {
            let pos = out
                .find("    if (failure != 0u)")
                .ok_or("missing CUDA status decoder")?;
            out.insert_str(
                pos,
                "    if (failure == 3u) throw std::runtime_error(\"device dimension overflow\");\n",
            );
        }
        Ok(out)
    }

    fn gpu_entry(&self, entry: &str) -> Result<usize> {
        if self.has_nat {
            return Err("Nat is outside the fixed-width GPU profile".into());
        }
        let id = self.entry(entry)?;
        let f = &self.functions[id];
        if !f.params.is_empty() || !matches!(f.ret, Ty::U32 | Ty::U64 | Ty::I32 | Ty::I64) {
            return Err("GPU entry must take no arguments and return U32, U64, I32 or I64".into());
        }
        Ok(id)
    }

    /// Emit a closed CUDA C++17 translation unit for a zero-argument integer
    /// entry. Parallel workers use 128 threads per block. Rejected device
    /// features are diagnosed instead of silently falling back to CPU work.
    pub fn cuda(&self, entry: &str) -> Result<String> {
        let id = self.gpu_entry(entry)?;
        self.device_trees().cuda_lowered(id)
    }

    fn cuda_lowered(&self, id: usize) -> Result<String> {
        let f = &self.functions[id];
        let plan = plan::build(self, id)?;
        let mut out = self.worker_runtime(include_str!("cuda/runtime.cuh"), &plan)?;
        if self.has_u64 {
            out.push_str(include_str!("cuda/wide.cuh"));
            out.push_str(include_str!("cuda/reduce64.cuh"));
        }
        if self.has_signed {
            out.push_str(include_str!("cuda/signed.cuh"));
        }
        out.push('\n');
        tuples(&mut out);
        for (order, device) in [(&plan.device, true), (&plan.host, false)] {
            for &i in order {
                let _ = writeln!(
                    out,
                    "{};",
                    signature(&self.functions[i], i, device, &plan.storage[i])?
                );
                bounded(&out)?;
            }
        }
        for &i in &plan.device {
            body::emit(&mut out, self, i, true, &plan.storage[i])?;
        }
        for &i in &plan.workers {
            dispatch::emit(&mut out, self, i, &plan.storage[i])?;
            bounded(&out)?;
        }
        for &i in &plan.host {
            body::emit(&mut out, self, i, false, &plan.storage[i])?;
        }
        let ret = value_type(&f.ret)?;
        let _ = writeln!(out, "static {ret} st_entry() {{ return st_h{id}(); }}");
        driver(&mut out, &f.ret);
        bounded(&out)?;
        Ok(out)
    }
}

fn driver(out: &mut String, ty: &Ty) {
    if ty.signed() {
        // Even the magnitude of the most negative value fits an unsigned word.
        out.push_str(&DRIVER.replace("StWord answer", "auto answer").replace(
            r#""%u\n", static_cast<unsigned>(answer)"#,
            r#""%s%llu\n", st_negative(answer) ? "-" : "", static_cast<unsigned long long>(st_magnitude(answer))"#,
        ));
    } else if ty == &Ty::U64 {
        out.push_str(
            &DRIVER
                .replace("StWord answer", "uint64_t answer")
                .replace("%u", "%llu")
                .replace("<unsigned>", "<unsigned long long>"),
        );
    } else {
        out.push_str(DRIVER);
    }
}

const DRIVER: &str = r#"
int main(int argc, char **) {
    if (argc != 1) return 1;
#ifdef _WIN32
    if (_setmode(_fileno(stdout), _O_BINARY) == -1) return 1;
#endif
    try {
        const StWord answer = st_entry();
        if (std::printf("%u\n", static_cast<unsigned>(answer)) < 0) return 1;
        return std::fflush(stdout) == 0 ? 0 : 1;
    } catch (const std::exception& error) {
        std::fprintf(stderr,"%s\n",error.what());
        return 1;
    }
}
"#;
