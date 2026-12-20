//! Untrusted producer for the scalar verdict protocol. Nothing in a bundle
//! is executable verifier code. A bundle contains one selected translation.
use super::{emit, hir, load, mir, native, tenet, write_file, Options, Path, Result};
use crate::ir::{Function, Inst, Program, Ty};
use std::fmt::Write;

fn schedule(f: &Function) -> Result<String> {
    let mut s = format!("{}\n", f.result);
    for inst in &f.body {
        match inst {
            Inst::Word(n) => writeln!(s, "word {n}"),
            Inst::Bit(b) => writeln!(s, "bit {}", u8::from(*b)),
            Inst::Binary(op, a, b) => writeln!(s, "{} {a} {b}", tenet::op_name(*op)),
            Inst::Select(c, a, b) => writeln!(s, "select {c} {a} {b}"),
            Inst::Call(..) => return Err("unresolved call in evidence".into()),
        }
        .expect("writing to String");
    }
    Ok(s)
}

fn ty(t: Ty) -> char {
    match t {
        Ty::Bool => 'b',
        Ty::U32 => 'w',
    }
}

fn frame(files: &[(&str, &str)]) -> String {
    files
        .iter()
        .map(|(_, s)| format!("{}\n{s}", s.len()))
        .collect()
}

fn borrow(files: &[(String, String)]) -> Vec<(&str, &str)> {
    files
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect()
}

pub(super) fn write(o: &Options) -> Result<String> {
    if o.verified || o.limit_set {
        return Err("unexpected option for evidence".into());
    }
    let dir = Path::new(o.output.as_deref().ok_or("expected -o DIR")?);
    let sources = load(&o.inputs, "sator")?;
    let specs = if o.contracts.is_empty() {
        vec![]
    } else {
        load(&o.contracts, "sator")?
    };
    let (sources, specs) = (borrow(&sources), borrow(&specs));
    if o.binary64 {
        if o.no_opt() {
            return Err("--no-opt does not apply to a binary64 kernel tree".into());
        }
        let m = crate::kernel::parse(&sources)?;
        float_bundle(dir, &sources, &specs, &m, &o.entry)?;
        return Ok(format!(
            "wrote unchecked binary64 evidence to {}",
            dir.display()
        ));
    }
    let first = sources
        .iter()
        .flat_map(|(_, s)| s.lines())
        .find_map(|s| s.split('#').next()?.split_whitespace().next());
    let scalar;
    let implementation = if first == Some("kernel") {
        scalar = crate::kernel::parse(&sources)?.scalar_source()?;
        vec![("pure kernel", scalar.as_str())]
    } else {
        sources.clone()
    };
    let p = if specs.is_empty() {
        hir::parse(&implementation)?
    } else {
        hir::parse_contract(&implementation, &specs)?
    };
    let opt = !o.no_opt();
    let f = mir::lower(&p, p.function(&o.entry)?, opt)?;
    bundle(dir, &sources, &specs, &p, &f, opt, None)?;
    Ok(format!(
        "wrote unchecked scalar evidence to {}",
        dir.display()
    ))
}

/// In a build the published buffers already exist. Pass those exact bytes
/// to Lean, even when an emitter would normally be deterministic.
pub(super) fn bundle(
    dir: &Path,
    sources: &[(&str, &str)],
    specs: &[(&str, &str)],
    p: &Program,
    f: &Function,
    opt: bool,
    build: Option<&tenet::Translations>,
) -> Result<()> {
    let mut original = format!("SATOR 1 {}\n", f.name);
    for (tag, group) in [("def", &p.functions), ("law", &p.laws)] {
        for m in group {
            let f = mir::lower(p, m, false)?;
            let types: String = f.params.iter().map(|(_, t)| ty(*t)).collect();
            writeln!(original, "{tag} {} {types}>{}", f.name, ty(f.ret)).unwrap();
            original.push_str(&schedule(&f)?);
        }
    }
    let target = schedule(f)?;
    let raw = native::certificate_body(f, opt)?;
    let plan = match raw.hints {
        None => "stack".to_owned(),
        Some(hints) => {
            let digits: String = hints
                .iter()
                .map(|h| char::from(b'0' + 2 * u8::from(h.flip) + u8::from(h.raw)))
                .collect();
            format!("registers {digits}")
        }
    };
    let proof = format!("{plan}\n{original}{target}");
    let mut files = vec![
        ("sources", frame(sources).into_bytes()),
        ("contracts", frame(specs).into_bytes()),
        ("source.ir", original.into_bytes()),
        ("target.ir", target.into_bytes()),
        ("proof", proof.into_bytes()),
    ];
    if let Some(t) = build {
        files.extend([
            ("body.x86", t.x86.clone()),
            ("linux.o", t.elf_object.clone()),
            ("windows.obj", t.coff_object.clone()),
            ("linux.elf", t.elf.clone()),
            ("windows.exe", t.pe.clone()),
            ("module.wasm", t.wasm.clone()),
            ("module.c", t.c.as_bytes().to_vec()),
            ("module.v", t.verilog.as_bytes().to_vec()),
            ("module.ptx", t.ptx.as_bytes().to_vec()),
        ]);
    } else {
        files.extend([
            ("body.x86", raw.bytes),
            ("linux.o", native::elf_object(f, opt)?),
            ("windows.obj", native::coff_object(f, opt)?),
            (
                "linux.elf",
                native::image_and_body(f, native::Target::Linux, opt)?.0,
            ),
            (
                "windows.exe",
                native::image_and_body(f, native::Target::Windows, opt)?.0,
            ),
            ("module.wasm", emit::wasm(f)?),
            ("module.c", emit::c(f)?.into_bytes()),
            ("module.v", emit::verilog(f)?.into_bytes()),
            ("module.ptx", emit::cuda(f)?.into_bytes()),
        ]);
    }
    std::fs::create_dir(dir).map_err(|e| format!("{} ({e})", dir.display()))?;
    for (name, bytes) in files {
        write_file(
            dir.join(name).to_str().ok_or("invalid evidence path")?,
            &bytes,
            false,
        )?;
    }
    Ok(())
}

pub(super) fn float_bundle(
    dir: &Path,
    sources: &[(&str, &str)],
    specs: &[(&str, &str)],
    m: &crate::kernel::Module,
    entry: &str,
) -> Result<String> {
    let tree = m.float_tree(entry)?;
    let rust = m.rust(entry)?;
    let source = frame(sources);
    let contract = frame(specs);
    std::fs::create_dir(dir).map_err(|e| format!("{} ({e})", dir.display()))?;
    for (name, data) in [
        ("sources", &source),
        ("contracts", &contract),
        ("source.ir", &tree),
        ("module.rs", &rust),
    ] {
        write_file(
            dir.join(name)
                .to_str()
                .ok_or("invalid binary64 evidence path")?,
            data.as_bytes(),
            false,
        )?;
    }
    Ok(rust)
}
