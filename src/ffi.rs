//! Scalar C ABI library emission. This path is kept separate from proof
//! checking and pure net optimizations. See proof/Interop.lean.
mod names;

use crate::hir::foreign::{self, Branch, Implementation, Item, Origin};
use crate::ir::{Id, Inst, Op, Ty};
use std::fmt::{self, Write};

/// Lowered scalar signature for the native linker. See proof/Mangle.lean.
pub(crate) fn typed_symbol(name: &str, result: Ty, args: impl IntoIterator<Item = Ty>) -> String {
    let tag = |ty| match ty {
        Ty::U32 => 'u',
        Ty::Bool => 'b',
    };
    let mut symbol = String::from("stl_");
    symbol.push(tag(result));
    symbol.extend(args.into_iter().map(tag));
    symbol.push('_');
    symbol.push_str(name);
    symbol
}

#[derive(Debug, Default)]
pub struct Library {
    pub c: String,
    pub header: String,
    pub rust: String,
}

/// Generate declarations for one linked, pure entry. Its body is emitted by
/// the scalar C printer even when the source also contains mathematical laws.
pub fn bindings(f: &crate::ir::Function) -> Result<Library, String> {
    let symbol = names::symbol(&f.name, false)?;
    let c = crate::emit::c(f)?;
    let args = if f.params.is_empty() {
        "void".into()
    } else {
        (0..f.params.len())
            .map(|i| format!("uint32_t stv_{i}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let params = (0..f.params.len())
        .map(|i| format!("stv_{i}: u32"))
        .collect::<Vec<_>>()
        .join(", ");
    let header=format!("#include <stdint.h>\n#ifdef __cplusplus\nextern \"C\"\n#endif\nuint32_t {symbol}({args});\n");
    let rust = format!("unsafe extern \"C\" {{\n    pub fn {symbol}({params}) -> u32;\n}}\n");
    Ok(Library { c, header, rust })
}

pub fn emit(sources: &[(&str, &str)]) -> Result<Library, String> {
    let items = foreign::parse(sources, names::symbol)?;
    let mut library = Library::default();
    generate(&mut library, &items).map_err(|_| "invalid library instruction layout".to_owned())?;
    Ok(library)
}

/// Trusted external definitions can have side effects. Validate the complete
/// input before making the first call, and evaluate the selected export once.
pub fn executable(sources: &[(&str, &str)], entry: &str) -> Result<String, String> {
    let items = foreign::parse(sources, names::symbol)?;
    let name = names::symbol(entry, false)?;
    let method = items
        .iter()
        .find(|it| it.symbol == name && matches!(it.implementation, Implementation::Define { .. }))
        .ok_or_else(|| format!("missing entry method '{entry}'"))?;
    let mut lib = Library::default();
    generate(&mut lib, &items).map_err(|_| "invalid library instruction layout".to_owned())?;
    Ok(with_main(lib.c, &name, &method.params))
}

/// Wrap one checked scalar export for a native C toolchain. The emitted
/// entry symbol and signature come from the validated lowered function.
pub(crate) fn scalar_executable(f: &crate::ir::Function) -> Result<String, String> {
    let source = crate::emit::c(f)?;
    let types: Vec<_> = f.params.iter().map(|(_, t)| *t).collect();
    Ok(with_main(source, &format!("st_{}", f.name), &types))
}

fn with_main(mut c: String, name: &str, params: &[Ty]) -> String {
    c.push_str(
        r#"
#include <stdio.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
int main(int argc, char **argv) {
  (void)argv;
"#,
    );
    let n = params.len();
    let _ = writeln!(c, "  if (argc != {}) return 2;", n + 1);
    if n > 0 {
        let _ = writeln!(c, "  uint32_t args[{n}];");
        c.push_str(
            r#"  for (int i = 1; i < argc; ++i) {
    const unsigned char *p = (const unsigned char *)argv[i];
    if (!*p) return 2;
    uint32_t word = 0;
    for (; *p; ++p) {
      if (*p < '0' || *p > '9') return 2;
      uint32_t d = *p - '0';
      if (word > (UINT32_MAX - d) / 10u) return 2;
      word = word * 10u + d;
    }
    args[i-1] = word;
  }
"#,
        );
        for (i, ty) in params.iter().enumerate() {
            if *ty == Ty::Bool {
                let _ = writeln!(c, "  if (args[{i}] > 1u) return 2;");
            }
        }
    }
    let args = (0..n)
        .map(|i| format!("args[{i}]"))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(c, "  uint32_t result = {name}({args});");
    c.push_str(
        r#"#ifdef _WIN32
  if (_setmode(_fileno(stdout), _O_BINARY) == -1) return 3;
#endif
  return printf("%u\n", (unsigned)result) < 0 || fflush(stdout) != 0 ? 3 : 0;
}
"#,
    );
    c
}

const PRELUDE: &str = r#"#include <stdint.h>
#include <limits.h>
_Static_assert(CHAR_BIT == 8 && UINT_MAX == 4294967295u, "32-bit unsigned int required");
_Static_assert(sizeof(uint32_t) == 4, "32-bit scalar ABI required");

#if defined(_WIN32)
#define ST_EXPORT __declspec(dllexport)
#elif defined(__GNUC__) || defined(__clang__)
#define ST_EXPORT __attribute__((visibility("default")))
#else
#define ST_EXPORT
#endif
"#;

fn generate(lib: &mut Library, items: &[Item]) -> fmt::Result {
    lib.c.push_str(PRELUDE);
    lib.header
        .push_str("#include <stdint.h>\n#ifdef __cplusplus\nextern \"C\" {\n#endif\n");
    lib.rust.push_str("unsafe extern \"C\" {\n");
    for item in items {
        let name = &item.symbol;
        writeln!(
            lib.c,
            "#ifdef {name}\n#error \"macro collision for {name}\"\n#endif"
        )?;
        let signature = signature(item);
        match item.implementation {
            Implementation::Import(origin) => {
                let tag = match origin {
                    Origin::C => "C",
                    Origin::Rust => "Rust",
                    Origin::Sator => "Sator",
                };
                writeln!(lib.c, "extern {signature}; /* {tag} import, C ABI */")?;
            }
            Implementation::Define { .. } => {
                writeln!(lib.c, "ST_EXPORT {signature};")?;
                writeln!(
                    lib.header,
                    "#ifdef {name}\n#error \"macro collision for {name}\"\n#endif\n{signature};"
                )?;
                let params = (0..item.params.len())
                    .map(|i| format!("stv_{i}: u32"))
                    .collect::<Vec<_>>()
                    .join(", ");
                writeln!(lib.rust, "    pub fn {name}({params}) -> u32;")?;
            }
        }
    }
    lib.header.push_str("#ifdef __cplusplus\n}\n#endif\n");
    lib.rust.push_str("}\n");

    for item in items {
        let Implementation::Define {
            code,
            branches,
            result,
        } = &item.implementation
        else {
            continue;
        };
        writeln!(lib.c, "\nST_EXPORT {} {{", signature(item))?;
        for (i, ty) in item.params.iter().enumerate() {
            if *ty == Ty::Bool {
                writeln!(lib.c, "  stv_{i} = stv_{i} != 0u;")?;
            }
            writeln!(lib.c, "  (void)stv_{i};")?;
        }
        emit_body(&mut lib.c, items, item.params.len(), code, branches)?;
        writeln!(lib.c, "  return stv_{result};\n}}")?;
    }
    Ok(())
}

fn signature(item: &Item) -> String {
    let args = if item.params.is_empty() {
        "void".into()
    } else {
        (0..item.params.len())
            .map(|i| format!("uint32_t stv_{i}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    format!("uint32_t {}({args})", item.symbol)
}

enum Marker {
    Start(Id, Id),
    Otherwise(Id, Id),
    Finish(Id, Id),
}

fn emit_body(
    out: &mut String,
    items: &[Item],
    arity: usize,
    code: &[Inst],
    branches: &[Branch],
) -> fmt::Result {
    let mut markers: Vec<Vec<Marker>> = (0..code.len()).map(|_| Vec::new()).collect();
    // Outer boundaries go first if the initial expression of a branch
    // opens another branch without emitting any intermediate values.
    for b in branches.iter().rev() {
        let Some(&Inst::Select(cond, yes, no)) = code.get(b.join) else {
            return Err(fmt::Error);
        };
        let dst = arity + b.join;
        markers[b.start].push(Marker::Start(dst, cond));
        markers[b.alternative].push(Marker::Otherwise(dst, yes));
        markers[b.join].push(Marker::Finish(dst, no));
    }

    for (index, (inst, events)) in code.iter().zip(markers).enumerate() {
        for event in events {
            match event {
                Marker::Start(dst, cond) => {
                    writeln!(out, "  uint32_t stv_{dst};\n  if (stv_{cond} != 0u) {{")?;
                }
                Marker::Otherwise(dst, yes) => {
                    writeln!(out, "  stv_{dst} = stv_{yes};\n  }} else {{")?;
                }
                Marker::Finish(dst, no) => {
                    writeln!(out, "  stv_{dst} = stv_{no};\n  }}")?;
                }
            }
        }
        let id = arity + index;
        // No call is nested in another expression with effects. Every
        // argument has already been evaluated in source order.
        if !matches!(inst, Inst::Select(..)) {
            write!(out, "  uint32_t stv_{id} = ")?;
            match inst {
                Inst::Word(x) => write!(out, "{x}u")?,
                Inst::Bit(x) => write!(out, "{}u", u32::from(*x))?,
                Inst::Binary(op, a, b) => write!(out, "stv_{a} {} stv_{b}", operator(*op))?,
                Inst::Call(callee, args) => {
                    let item = &items[*callee];
                    write!(out, "{}(", item.symbol)?;
                    for (n, arg) in args.iter().enumerate() {
                        if n > 0 {
                            out.push_str(", ");
                        }
                        write!(out, "stv_{arg}")?;
                    }
                    out.push(')');
                    if item.result == Ty::Bool {
                        out.push_str(" != 0u");
                    }
                }
                Inst::Select(..) => return Err(fmt::Error),
            }
            out.push_str(";\n");
        }
        // Discarding a value is allowed, including a foreign call's result.
        writeln!(out, "  (void)stv_{id};")?;
    }
    Ok(())
}

fn operator(op: Op) -> &'static str {
    match op {
        Op::Add => "+",
        Op::Sub => "-",
        Op::Mul => "*",
        Op::And => "&",
        Op::Or => "|",
        Op::Xor => "^",
        Op::Eq => "==",
        Op::Ne => "!=",
        Op::Lt => "<",
        Op::Le => "<=",
        Op::Gt => ">",
        Op::Ge => ">=",
    }
}

#[cfg(test)]
mod tests;
