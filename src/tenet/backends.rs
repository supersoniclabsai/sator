//! Per-method translation validation. The Lean input has no imports from
//! the workspace. All proof modules are embedded in the compiler binary.
use super::{append_module, body, laws, Function, Obligations, Program, Ty};
use crate::{emit, mir, native};
use std::fmt::Write as _;

pub(super) const MODULES: &[&str] = &[
    include_str!("../../proof/Core.lean"),
    include_str!("../../proof/Target.lean"),
    include_str!("../../proof/X86.lean"),
    include_str!("../../proof/Register.lean"),
    include_str!("../../proof/RegisterBytes.lean"),
    include_str!("../../proof/RegisterMachine.lean"),
    include_str!("../../proof/Link.lean"),
    include_str!("../../proof/Hir.lean"),
    include_str!("../../proof/HirCore.lean"),
    include_str!("../../proof/Interop.lean"),
    include_str!("../../proof/CAbi.lean"),
    include_str!("../../proof/Object.lean"),
    include_str!("../../proof/Mangle.lean"),
    include_str!("../../proof/Mir.lean"),
    include_str!("../../proof/MirCore.lean"),
    include_str!("../../proof/Batch.lean"),
    include_str!("../../proof/Bytes.lean"),
    include_str!("../../proof/Leaf.lean"),
    include_str!("../../proof/Containers.lean"),
    include_str!("../../proof/ObjectBytes.lean"),
    include_str!("../../proof/Image.lean"),
    include_str!("../../proof/ImageBytes.lean"),
    include_str!("../../proof/Startup.lean"),
    include_str!("../../proof/Laws.lean"),
    include_str!("../../proof/CAbiBytes.lean"),
    include_str!("../../proof/Certificate.lean"),
    include_str!("../../proof/Wasm.lean"),
    include_str!("../../proof/WasmBytes.lean"),
    include_str!("../../proof/TextBytes.lean"),
    include_str!("../../proof/Native.lean"),
    include_str!("../../proof/Calling.lean"),
    include_str!("../../proof/FrameSafety.lean"),
    include_str!("../../proof/Artifacts.lean"),
];

/// Keep the exact artifact bytes together with the obligations generated
/// from them. The CLI writes the stored buffers only after Lean accepts.
pub struct Translations {
    pub proof: Obligations,
    pub wasm: Vec<u8>,
    pub x86: Vec<u8>,
    pub elf: Vec<u8>,
    pub pe: Vec<u8>,
    pub elf_object: Vec<u8>,
    pub coff_object: Vec<u8>,
    pub c: String,
    pub verilog: String,
    pub ptx: String,
}

fn ty(t: Ty) -> &'static str {
    match t {
        Ty::Bool => ".bit",
        Ty::U32 => ".word",
    }
}

fn read32(bytes: &[u8], at: usize) -> Result<usize, String> {
    let field = bytes.get(at..at + 4).ok_or("missing object header")?;
    Ok(u32::from_le_bytes(field.try_into().expect("four bytes")) as usize)
}

fn section(bytes: &[u8], at: usize, n: usize) -> Result<&[u8], String> {
    bytes
        .get(at..at.checked_add(n).ok_or("section overflow")?)
        .ok_or_else(|| "missing object section".into())
}

/// Lossless spelling of emitted ASCII for the kernel. Keeping decimal tokens
/// separate avoids reducing long chains of String.append inside an equality.
fn parts(mut s: &str, label_length: usize) -> Result<String, String> {
    if !s.bytes().all(|b| b == b'\n' || (32..=126).contains(&b)) {
        return Err("non-ASCII character in emitted text".into());
    }
    // One maximal token per part. The symbol prefix and name are two
    // distinct parts, even when the next block starts between them.
    let mut out = String::from("[[");
    let mut used = 0;
    let mut next = |out: &mut String| {
        match used {
            0 => {}
            256 => {
                out.push_str("], [");
                used = 0;
            }
            _ => out.push_str(", "),
        }
        used += 1;
    };
    while !s.is_empty() {
        next(&mut out);
        let b = s.as_bytes()[0];
        if let Some(rest) = s.strip_prefix("st_") {
            let label = rest
                .get(..label_length)
                .ok_or("incomplete backend symbol")?;
            out.push_str("lit \"st_\"");
            next(&mut out);
            let _ = write!(out, "label {:?}", label.as_bytes());
            s = &rest[label_length..];
        } else if b.is_ascii_digit() {
            let n = s.bytes().take_while(u8::is_ascii_digit).count();
            if n > 1 && b == b'0' {
                return Err("noncanonical decimal token in backend output".into());
            }
            let _ = write!(out, "num {}", &s[..n]);
            s = &s[n..];
        } else {
            let n = s
                .bytes()
                .take_while(|ch| ch.is_ascii_alphabetic() || *ch == b'_')
                .count()
                .max(1);
            let _ = write!(out, "lit {:?}", &s[..n]);
            s = &s[n..];
        }
    }
    out.push_str("]]");
    Ok(out)
}

fn closed_image(
    f: &Function,
    target: native::Target,
    registers: bool,
    raw: &[u8],
) -> Result<Vec<u8>, String> {
    let (bytes, range) = native::image_and_body(f, target, registers)?;
    if bytes.get(range) != Some(raw) {
        return Err("native image payload differs from the checked body".into());
    }
    Ok(bytes)
}

/// Split the emitted file into exactly the chunks of Startup.chunks.
/// These sizes control only where to split. The kernel compares every
/// chunk and proves that joining them gives the entire executable.
fn image_parts<'a>(
    mut file: &'a [u8],
    f: &Function,
    body: usize,
    windows: bool,
) -> Result<Vec<&'a [u8]>, String> {
    let (header, setup, argument, last, output) = if windows {
        (512, 70, 110, 37, 123)
    } else {
        (176, 27, 79, 0, 81)
    };
    let args = f
        .params
        .iter()
        .map(|(_, t)| argument + if *t == Ty::Bool { 9 } else { 0 });
    let mut parts = Vec::with_capacity(f.params.len() + 6);
    for size in [header, setup]
        .into_iter()
        .chain(args)
        .chain([last, body, output])
    {
        let (part, rest) = file
            .split_at_checked(size)
            .ok_or("truncated native executable")?;
        parts.push(part);
        file = rest;
    }
    parts.push(file);
    Ok(parts)
}

/// Generate a self-contained Lean script for all inputs and all in-bounds
/// lanes of the same pure, linked scalar method.
pub fn backends(p: &Program, f: &Function) -> Result<Translations, String> {
    backends_with_registers(p, f, true)
}

/// Use the same allocation policy as the requested native build, including
/// spill slots and the accumulator path for explicit unoptimized builds.
pub fn backends_with_registers(
    p: &Program,
    f: &Function,
    registers: bool,
) -> Result<Translations, String> {
    p.validate()?;
    let original = mir::lower(p, p.function(&f.name)?, false)?;
    if f.params != original.params || f.ret != original.ret {
        return Err("fusion changed the method signature".into());
    }
    if f.params.len() + f.body.len() + original.body.len() > 512 {
        return Err("method exceeds Lean expansion limit".into());
    }
    let c = emit::c(f)?;
    let wasm = emit::wasm(f)?;
    let verilog = emit::verilog(f)?;
    let ptx = emit::cuda(f)?;
    let payload = native::certificate_body(f, registers)?;
    let x86 = payload.bytes;
    let elf = closed_image(f, native::Target::Linux, registers, &x86)?;
    let pe = closed_image(f, native::Target::Windows, registers, &x86)?;
    let elf_object = native::elf_object(f, registers)?;
    let coff_object = native::coff_object(f, registers)?;
    let sh = read32(&elf_object, 40)? + 64;
    let sysv = section(
        &elf_object,
        read32(&elf_object, sh + 24)?,
        read32(&elf_object, sh + 32)?,
    )?;
    let win = section(
        &coff_object,
        read32(&coff_object, 40)?,
        read32(&coff_object, 36)?,
    )?;
    let unwind = section(
        &coff_object,
        read32(&coff_object, 80)?,
        read32(&coff_object, 76)?,
    )?;

    let domain = if original == *f {
        None
    } else {
        laws::Domain::infer(&original, f)
    };
    let mut text = String::from("import Std\n");
    for module in MODULES {
        append_module(&mut text, module);
        text.push('\n');
    }
    let masks = domain.is_none() && original != *f && super::masked_arithmetic(&original);
    if masks {
        super::arithmetic_modules(&mut text);
    }
    if domain.is_some() {
        append_module(&mut text, laws::MODEL);
    }
    text.push_str("open Sator Sator.Core Sator.Laws Sator.Certificate\nset_option linter.unusedSimpArgs false\n");
    if masks {
        text.push_str("open scoped Sator.ArithmeticRewrite\n");
    }
    text.push_str("set_option maxRecDepth 16384\nset_option maxHeartbeats 10000000\nopen Sator.TextBytes.Part\n");
    let types = f
        .params
        .iter()
        .map(|(_, t)| ty(*t))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(text, "def stLabel : List Nat := {:?}", f.name.as_bytes());
    let _ = writeln!(text, "def stTypes : List Ty := [{types}]");
    let _ = writeln!(text, "def stRet : Ty := {}", ty(f.ret));
    body(&mut text, "stOriginal", &original)?;
    body(&mut text, "stTarget", f)?;
    let finite = domain
        .map(|d| d.backend(&mut text, &original, f))
        .transpose()?;
    let _ = writeln!(text, "def stX86 : List Nat := {x86:?}");
    let native_proof = if let Some(hints) = payload.hints {
        text.push_str("def stPlan : Native.Plan := .registers [");
        for (i, h) in hints.iter().enumerate() {
            if i != 0 {
                text.push_str(", ");
            }
            let _ = write!(text, "⟨{},{}⟩", h.flip, h.raw);
        }
        text.push_str("]\n");
        "by\n  intro ops args initial\n  rfl"
    } else {
        text.push_str("def stPlan : Native.Plan := .stack\n");
        "rfl"
    };
    let _ = writeln!(text, "def stSysV : List Nat := {sysv:?}");
    let _ = writeln!(text, "def stWin : List Nat := {win:?}");
    let _ = writeln!(text, "def stUnwind : List Nat := {unwind:?}");
    let _ = writeln!(text, "def stELF : List Nat := {elf_object:?}");
    let _ = writeln!(text, "def stCOFF : List Nat := {coff_object:?}");
    for (name, image, windows) in [("stLinux", &elf, false), ("stWindows", &pe, true)] {
        let chunks = image_parts(image, f, x86.len(), windows)?;
        let _ = writeln!(
            text,
            "noncomputable def {name} : List (List Nat) := {chunks:?}"
        );
    }
    let _ = writeln!(text, "def stWasm : List Nat := {wasm:?}");
    for (name, source) in [("stC", &c), ("stRTL", &verilog), ("stPTX", &ptx)] {
        let _ = writeln!(
            text,
            "noncomputable def {name} : List TextBytes.Parts := {}",
            parts(source, f.name.len())?
        );
    }
    text.push_str("noncomputable def stFiles : Artifacts.Files := ⟨stX86,stSysV,stWin,stUnwind,stELF,stCOFF,stLinux.flatten,stWindows.flatten,stWasm,TextBytes.render stC.flatten,TextBytes.render stRTL.flatten,TextBytes.render stPTX.flatten,stPlan⟩\n");
    text.push_str("theorem stValid : Valid stTypes stRet stOriginal stTarget := by\n  refine ⟨rfl,rfl,rfl,?_⟩\n  intro ρ good\n");
    if original == *f {
        text.push_str("  rfl\n");
    } else {
        for (i, (_, t)) in f.params.iter().enumerate() {
            if *t == Ty::Bool {
                let _ = writeln!(
                    text,
                    "  have _h{i} : ρ {i} = 0 ∨ ρ {i} = 1 := good {i} .bit rfl"
                );
            }
        }
        if let Some(table) = finite {
            text.push_str(&table);
        } else {
            super::symbolic(&mut text, "stOriginal", "stTarget", masks);
        }
    }
    let _ = write!(
        text,
        r#"theorem stNative : Native.Certified stFiles.plan stTarget stFiles.x86 := {native_proof}
theorem stExact : Artifacts.Exact stLabel stTypes stRet stTarget stFiles := by
  refine ⟨by decide, by decide, by decide, stNative, rfl, rfl, rfl, rfl, rfl,
    by decide, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · exact Startup.join (parts := stLinux) rfl
  · exact Startup.join (parts := stWindows) rfl
  -- Reduce field projections before unification so a wide method never
  -- needs to reduce the whole rendered string to compare the two sides.
  · dsimp only [stFiles]
    exact Artifacts.c_parts (out := stRet) (parts := stC) rfl
  · dsimp only [stFiles]
    exact Artifacts.rtl_parts (parts := stRTL) rfl
  · dsimp only [stFiles]
    exact Artifacts.ptx_parts (parts := stPTX) rfl
theorem stAgreement : Artifacts.Checked stLabel stTypes stRet stOriginal stTarget stFiles :=
  Artifacts.verified stValid stExact
#print axioms stValid
#print axioms stNative
#print axioms stExact
#print axioms stAgreement
"#,
    );
    let proof = Obligations {
        text,
        names: vec![f.name.clone()],
        audits: vec![
            "stValid".into(),
            "stNative".into(),
            "stExact".into(),
            "stAgreement".into(),
        ],
    };
    Ok(Translations {
        proof,
        wasm,
        x86,
        elf,
        pe,
        elf_object,
        coff_object,
        c,
        verilog,
        ptx,
    })
}

#[cfg(test)]
mod tests {
    use super::parts;

    #[test]
    fn symbols_can_straddle_text_blocks() {
        let raw = format!("{}st_f(", " ".repeat(255));
        let text = parts(&raw, 1).unwrap();
        assert_eq!(text.matches("], [").count(), 1);
        assert!(text.ends_with(r#"lit "st_"], [label [102], lit "("]]"#));
        assert!(parts("st_f", 2).is_err());
        assert!(parts("000", 0).is_err());
        assert!(parts("é", 0).is_err());
    }
}
