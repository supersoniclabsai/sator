//! Pure, post-link C11 target. Its exact byte printer is Sator.CAbi.text
//! in proof/CAbi.lean. Foreign declarations take a separate path in ffi.rs.

use super::{infix, validate, Function, Inst, Ty};
use std::fmt::Write;

const PROLOGUE: &str = "\
#include <stdint.h>
#include <limits.h>
_Static_assert(CHAR_BIT == 8 && UINT_MAX == 4294967295u && sizeof(uint32_t) == 4, \"32-bit ABI required\");
";

/// Emit one closed method. The entry point uses a 32-bit unsigned ABI
/// for every input and the return value, with Boolean input normalization.
pub fn c(f: &Function) -> Result<String, String> {
    validate(f)?;
    if f.params.len() > 127 {
        return Err("C target accepts up to 127 arguments".into());
    }
    let mut out = String::from(PROLOGUE);
    let _ = writeln!(
        out,
        "#ifdef st_{}\n#error export macro collision\n#endif\n",
        f.name
    );
    let _ = write!(out, "uint32_t st_{}(", f.name);
    if f.params.is_empty() {
        out.push_str("void");
    }
    for i in 0..f.params.len() {
        if i != 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "uint32_t stv_{i}");
    }
    out.push_str(") {\n");
    for (i, (_, ty)) in f.params.iter().enumerate() {
        if *ty == Ty::Bool {
            let _ = writeln!(out, "  stv_{i} = stv_{i} != 0u;");
        }
        let _ = writeln!(out, "  (void)stv_{i};");
    }
    for (k, inst) in f.body.iter().enumerate() {
        let i = f.params.len() + k;
        let _ = write!(out, "  uint32_t stv_{i} = ");
        match *inst {
            Inst::Word(w) => {
                let _ = write!(out, "{w}u");
            }
            Inst::Bit(b) => {
                let _ = write!(out, "{}u", u32::from(b));
            }
            Inst::Binary(op, a, b) => {
                let _ = write!(out, "stv_{a} {} stv_{b}", infix(op));
            }
            Inst::Select(cond, a, b) => {
                let _ = write!(out, "stv_{cond} ? stv_{a} : stv_{b}");
            }
            Inst::Call(..) => return Err("unresolved call in pure C".into()),
        }
        let _ = writeln!(out, ";\n  (void)stv_{i};");
    }
    let _ = writeln!(out, "  return stv_{};\n}}", f.result);
    Ok(out)
}

/// A portable second export for the typed object ABI. Use a forwarding
/// function where direct aliases are unavailable, e.g. Mach-O.
pub fn object_source(f: &Function) -> Result<String, String> {
    let mut out = c(f)?;
    let typed = crate::ffi::typed_symbol(&f.name, f.ret, f.params.iter().map(|p| p.1));
    let decls = if f.params.is_empty() {
        "void".to_string()
    } else {
        (0..f.params.len())
            .map(|i| format!("uint32_t stv_{i}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let args = (0..f.params.len())
        .map(|i| format!("stv_{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(
        out,
        "uint32_t {typed}({decls}) {{ return st_{}({args}); }}",
        f.name
    );
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{hir, mir};

    fn checked(text: &str) -> Function {
        let p = hir::parse(&[("unit.sator", text)]).unwrap();
        mir::lower(&p, &p.functions[0], false).unwrap()
    }

    #[test]
    fn pure_abi_and_numbered_slots_are_deterministic() {
        let mut f = checked("def choose(a:U32, b:Bool):U32\nif b\na\nelse\n4294967295\nend\nend");
        let s = c(&f).unwrap();
        assert_eq!(s, c(&f).unwrap());
        assert!(s.ends_with("uint32_t st_choose(uint32_t stv_0, uint32_t stv_1) {\n  (void)stv_0;\n  stv_1 = stv_1 != 0u;\n  (void)stv_1;\n  uint32_t stv_2 = 4294967295u;\n  (void)stv_2;\n  uint32_t stv_3 = stv_1 ? stv_0 : stv_2;\n  (void)stv_3;\n  return stv_3;\n}\n"));
        assert!(s.is_ascii() && !s.contains('\r'));
        f.params[0].0 = "not C syntax!).".into();
        assert_eq!(s, c(&f).unwrap());
        f.name = "bad()".into();
        assert!(c(&f).is_err());
        f.name = "test".into();
        f.body.push(Inst::Call(0, vec![]));
        assert!(c(&f).is_err());
        let mut wide = checked("def z():Bool\ntrue\nend");
        assert!(c(&wide).unwrap().contains("st_z(void)"));
        wide.params = (0..128).map(|i| (i.to_string(), Ty::Bool)).collect();
        assert!(c(&wide).is_err());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn compiled_c_matches_reduction_for_all_operators() {
        use std::{fs, process::Command, time::SystemTime};
        let dir = std::env::temp_dir().join(format!(
            "sator-pure-c-{}-{}",
            std::process::id(),
            SystemTime::now()
                .duration_since(SystemTime::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir(&dir).unwrap();
        let mut source = String::new();
        let mut tests = String::from("int main(void) {\n");
        let operators = [
            "+", "-", "*", "&", "|", "^", "==", "!=", "<", "<=", ">", ">=",
        ];
        for (i, op) in operators.iter().enumerate() {
            let ty = if i < 6 { "U32" } else { "Bool" };
            let f = checked(&format!("def p{i}(a:U32,b:U32):{ty}\na {op} b\nend"));
            let net = mir::Net::compile(&f).unwrap();
            source += &c(&f).unwrap();
            for x in [0, 1, 17, 0x8000_0000, u32::MAX] {
                for y in [0, 1, 17, 0x7fff_ffff, u32::MAX] {
                    let expected = net.reduce(&[x, y]).unwrap();
                    writeln!(tests, "if (st_p{i}({x}u, {y}u) != {expected}u) return 1;").unwrap();
                }
            }
        }
        source += &c(&checked(
            "def selectbit(flag:Bool,x:U4):U4\nif flag\nx + 1\nelse\n7\nend\nend",
        ))
        .unwrap();
        source += &c(&checked("def truth(a:Bool):Bool\na\nend")).unwrap();
        source += &c(&checked("def fixed():Bool\ntrue\nend")).unwrap();
        tests += "if (st_selectbit(8u,31u) != 0u || st_selectbit(0u,31u) != 7u) return 2;\n";
        tests += "if (st_truth(17u) != 1u || st_truth(0u) != 0u || st_fixed() != 1u) return 3;\n";
        source += &tests;
        source += "return 0;\n}\n";
        let input = dir.join("check.c");
        let output = dir.join("check");
        fs::write(&input, source).unwrap();
        assert!(Command::new("cc")
            .args([
                "-std=c11",
                "-pedantic",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-O3"
            ])
            .arg(&input)
            .arg("-o")
            .arg(&output)
            .status()
            .unwrap()
            .success());
        assert!(Command::new(&output).status().unwrap().success());
        fs::remove_file(input).unwrap();
        fs::remove_file(output).unwrap();
        fs::remove_dir(dir).unwrap();
    }
}
