//! The scalar compiler's SATOR backend runs on data, never on a user
//! supplied compiler plugin. Only the reviewed source below is compiled.
use super::{fs, standalone, Options, Result, Stage};
use crate::{
    ir::{Function, Inst, Op, Ty},
    kernel,
};

const BACKEND: &str = include_str!("../../../opera/wasm.sator");

fn mir(f: &Function) -> Result<Vec<u8>> {
    crate::emit::validate(f)?;
    if f.params.len() > 1000 || f.body.len() + f.params.len() > 50000 {
        return Err("function exceeds portable Wasm parameter or local limit".into());
    }
    let mut words = vec![
        f.name.len() as u32,
        f.params.len() as u32,
        f.body.len() as u32,
        f.result as u32,
        u32::from(f.ret == Ty::Bool),
    ];
    words.extend(f.name.bytes().map(u32::from));
    words.extend(f.params.iter().map(|(_, t)| u32::from(*t == Ty::Bool)));
    for inst in &f.body {
        words.extend(match *inst {
            Inst::Word(n) => [0, n, 0, 0],
            Inst::Bit(b) => [1, b.into(), 0, 0],
            Inst::Select(c, y, n) => [2, c as u32, y as u32, n as u32],
            Inst::Binary(op, x, y) => {
                let tag = match op {
                    Op::Add => 3,
                    Op::Sub => 4,
                    Op::Mul => 5,
                    Op::And => 6,
                    Op::Or => 7,
                    Op::Xor => 8,
                    Op::Eq => 9,
                    Op::Ne => 10,
                    Op::Lt => 11,
                    Op::Le => 12,
                    Op::Gt => 13,
                    Op::Ge => 14,
                };
                [tag, x as u32, y as u32, 0]
            }
            Inst::Call(..) => return Err("unresolved call in Wasm backend".into()),
        });
    }
    Ok(words.into_iter().flat_map(u32::to_le_bytes).collect())
}

fn emit(input: &[u8]) -> Result<Vec<u8>> {
    run_stage("opera/wasm.sator", BACKEND, input)
}

/// Rust compiles the bundled compiler once. The compiler then consumes
/// its own original source as data and emits the first standalone Wasm.
pub(in crate::cli) fn seed(o: &Options) -> Result<String> {
    const COMPILER: &str = include_str!("../../../opera/compiler.sator");
    let usage = "usage: opera bootstrap [--verified opera/compiler.sator] -o compiler.wasm";
    if o.explicit_entry
        || o.no_opt
        || o.limit_set
        || o.inputs.len() != usize::from(o.verified)
        || !o.contracts.is_empty()
        || o.gpu.is_some()
    {
        return Err(usage.into());
    }
    let path = o.output.as_deref().ok_or(usage)?;
    let entry = b"compile";
    let input: Vec<_> = std::iter::once(entry.len() as u32)
        .chain(entry.iter().copied().chain(COMPILER.bytes()).map(u32::from))
        .flat_map(u32::to_le_bytes)
        .collect();
    let bytes = run_stage("opera/compiler.sator", COMPILER, &input)?;
    if !bytes.starts_with(b"\0asm\x01\0\0\0") {
        return Err("invalid bootstrap module header".into());
    }
    // The requested source is an independent specification. Never execute
    // it as the seed. Check the exact in-memory result before publishing.
    if o.verified {
        let stage = Stage::new()?;
        let image = stage.0.join("seed.wasm");
        fs::write(&image, &bytes).map_err(|e| e.to_string())?;
        let request = Options {
            command: "verify".into(),
            inputs: o.inputs.clone(),
            kernel_wasm: true,
            self_host: true,
            entry: "compile".into(),
            wasm_file: Some(image.to_str().ok_or("invalid staging path")?.into()),
            ..Options::default()
        };
        let verdict = super::verdict::run(&request)?;
        let written = super::super::write_file(path, &bytes, false)?;
        return Ok(format!("{verdict}\n{written}"));
    }
    super::super::write_file(path, &bytes, false)
}

fn run_stage(name: &str, implementation: &str, input: &[u8]) -> Result<Vec<u8>> {
    let stage = Stage::new()?;
    let src = stage.0.join("input.words");
    let dst = stage.0.join("output.wasm");
    fs::write(&src, input).map_err(|e| e.to_string())?;
    let host = Options {
        command: "run".into(),
        args: [src, dst.clone()]
            .into_iter()
            .map(|p| {
                p.into_os_string()
                    .into_string()
                    .map_err(|_| "expected UTF-8 staging path".to_owned())
            })
            .collect::<Result<_>>()?,
        ..Options::default()
    };
    let backend = kernel::parse(&[(name, implementation)])?;
    let count = standalone(&host, &backend.compiler_stage()?, false)?;
    let bytes = fs::read(dst).map_err(|e| e.to_string())?;
    if bytes.is_empty() || count != bytes.len().to_string() {
        return Err("inconsistent SATOR backend output".into());
    }
    Ok(bytes)
}

/// Publish the bytes produced by SATOR only after comparison with the
/// module that went through the translation certificate.
pub(in crate::cli) fn compile(f: &Function, checked: &[u8]) -> Result<Vec<u8>> {
    let bytes = emit(&mir(f)?)?;
    if bytes != checked {
        return Err("SATOR Wasm backend differs from the checked module".into());
    }
    Ok(bytes)
}

#[cfg(test)]
mod tests;
#[cfg(test)]
mod typing;
