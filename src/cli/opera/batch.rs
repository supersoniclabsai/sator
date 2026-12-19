//! One CUDA launch for independent scalar inputs. See proof/ScalarGpu.lean.
use super::Result;
use crate::ir::{Function, Ty};
use std::fmt::Write;

fn symbol(f: &Function) -> Result<String> {
    let name = &f.name;
    if name.is_empty()
        || name.starts_with('_')
        || name.contains("__")
        || name.len() > 22
        || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        || f.params.len() > 1 << 20
    {
        return Err("CUDA batches need a portable entry name of at most 22 characters".into());
    }
    Ok(format!("st_batch_{name}"))
}

pub(crate) fn bindings(f: &Function, rust: bool) -> Result<String> {
    let export = symbol(f)?;
    let layout = format!(
        "{} columns, input[i * n + j] holds argument i for result j",
        f.params.len()
    );
    Ok(if rust {
        format!("// {layout}\nunsafe extern \"C\" {{\n    pub fn {export}(input: *const u32, words: usize, output: *mut u32, n: usize) -> i32;\n}}\n")
    } else {
        format!("#include <stdint.h>\n#include <stddef.h>\n/* {layout} */\n#ifdef __cplusplus\nextern \"C\"\n#endif\nint {export}(const uint32_t *input, size_t words, uint32_t *output, size_t n);\n")
    })
}

/// Called only with a native image produced by Session::assemble from
/// the corresponding entry. Use the exact same bytes for all products.
pub(crate) fn host(f: &Function, cubin: &[u8], binary: bool) -> Result<String> {
    let export = symbol(f)?;
    if cubin.len() > 32 * 1024 * 1024 {
        return Err("embedded CUDA image exceeds 32 MiB".into());
    }
    let mut src = format!(
        "#include <stddef.h>\n#define ST_ENTRY {export}\nstatic const char st_kernel[] = \"st_{}\";\nstatic const size_t st_arity = {};\nstatic const int st_output_bit = {};\nstatic const unsigned char st_bits[] = {{\n",
        f.name, f.params.len(), u8::from(f.ret == Ty::Bool)
    );
    for row in f.params.chunks(32) {
        for (_, ty) in row {
            src.push_str(if *ty == Ty::Bool { "1," } else { "0," });
        }
        src.push('\n');
    }
    // The sentinel also gives nullary signatures a valid C11 array.
    src.push_str("0};\n_Alignas(16) static const unsigned char st_image[] = {\n");
    src.reserve(cubin.len() * 5);
    for row in cubin.chunks(32) {
        for &b in row {
            let _ = write!(src, "{b},");
        }
        src.push('\n');
    }
    src.push_str("};\n");
    src.push_str(include_str!("batch.c"));
    if binary {
        src.push('\n');
        src.push_str(include_str!("batch_main.c"));
    }
    Ok(src)
}

#[cfg(test)]
mod tests;
