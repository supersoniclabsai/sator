//! Only the compiler bundled at Cargo build time is executable. A source
//! passed for independent verification is always treated as data.
use super::{fs, target, write_file, Optimization, Options, Result, Stage};
use crate::ir::{Function, Inst, Op, Ty};

const COMPILER: &str = include_str!("../../../opera/compiler.sator");
const SOURCE: &str = include_str!(concat!(env!("OUT_DIR"), "/opera.sator"));

#[allow(
    clippy::all,
    dead_code,
    non_snake_case,
    unconditional_recursion,
    unused_assignments,
    unused_comparisons,
    unused_mut,
    unused_parens,
    unused_variables
)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/opera.rs"));
}

fn bytes(words: Vec<u32>) -> Result<Vec<u8>> {
    words
        .into_iter()
        .map(|n| u8::try_from(n).map_err(|_| "invalid SATOR output byte".to_owned()))
        .collect()
}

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
    if !input.len().is_multiple_of(4) || input.len() > 1 << 20 {
        return Err("invalid staged input".into());
    }
    let (chunks, _) = input.as_chunks::<4>();
    let words: Vec<_> = chunks.iter().copied().map(u32::from_le_bytes).collect();
    let output = generated::scalar_wasm(&words);
    if output.is_empty() {
        return Err("SATOR backend rejected MIR".into());
    }
    bytes(output)
}

// Mirror the autonomous file ABI with one already loaded, joined source.
// An empty result lets the host select a broader backend when available.
fn product(o: &Options, source: &str, entry: &str) -> Result<Option<String>> {
    let mut input = vec![0];
    let mut args = vec![o.command.as_str(), "input.sator", "--entry", entry];
    if o.command != "x86" {
        args.extend(["--target", target(o)]);
    }
    args.extend([o.level().flag(), "-o", "output"]);
    for arg in args {
        input.extend(arg.bytes().map(u32::from));
        input.push(0);
    }
    if source.is_empty() || input.len() + source.len() >= 524288 {
        return Ok(None);
    }
    input[0] = (input.len() - 1) as u32;
    let plan = generated::compile(&input);
    if plan.len() != 202 || plan[137] != 1 || plan[138] != 1 {
        return Ok(None);
    }
    input.extend(source.bytes().map(u32::from));
    let result = generated::compile(&input);
    if result.is_empty() {
        return Ok(None);
    }
    let path = o.output.as_deref().ok_or("expected -o output file")?;
    write_file(path, &bytes(result)?, plan[6] != 0).map(Some)
}

/// Called after host type checking, outside all certificate paths. Broader
/// language constructs retain their existing fallback. Native Swift output
/// has no fallback and must be accepted by the self-hosted implementation.
pub(in crate::cli) fn application(
    o: &Options,
    sources: &[(&str, &str)],
    kernel: bool,
) -> Result<Option<String>> {
    let name = target(o);
    if o.verified || !o.contracts.is_empty() || !o.links.is_empty() {
        return Ok(None);
    }
    // The ordinary kernel host also promises detailed I/O diagnostics,
    // regular-file checks, 32 MiB inputs and ROTAS thread selection.
    if kernel && matches!(o.target.as_deref(), None | Some("host")) {
        return Ok(None);
    }
    let use_stage = match o.command.as_str() {
        "build" => match name {
            "swift" | "c" | "macos-arm64" => true,
            "linux-x64" | "windows-x64" => kernel || o.level() >= Optimization::O2,
            "wasm" => !kernel && o.level() >= Optimization::O2,
            _ => false,
        },
        "obj" => !kernel && matches!(name, "linux-x64" | "windows-x64" | "macos-arm64"),
        "lib" => matches!(name, "swift" | "c"),
        "x86" => !kernel && o.level() >= Optimization::O2,
        _ => false,
    };
    if !use_stage {
        return Ok(None);
    }
    let source = sources
        .iter()
        .map(|(_, text)| *text)
        .collect::<Vec<_>>()
        .join("\n");
    // Keep the host decimal floating-point CLI distinct from the portable
    // binary64 ABI, which receives and returns raw bit patterns.
    if kernel
        && !matches!(name, "swift" | "macos-arm64" | "c")
        && (source.contains("F64") || source.contains("f64"))
    {
        return Ok(None);
    }
    let result = product(o, &source, &o.entry)?;
    if result.is_none() && matches!(name, "swift" | "c") {
        return Err(format!(
            "unsupported {name} entry or source exceeds the native compiler limits"
        ));
    }
    Ok(result)
}

pub(in crate::cli) fn seed(o: &Options) -> Result<String> {
    let usage = "usage: opera bootstrap [--source | --native | --target name | --verified opera/compiler.sator] [-O0..3] -o file";
    if o.explicit_entry
        || o.limit_set
        || o.inputs.len() != usize::from(o.verified)
        || !o.contracts.is_empty()
        || o.gpu.is_some()
        || (o.bootstrap_source && o.target.is_some())
        || (o.verified && (o.bootstrap_source || o.target.is_some() || o.no_opt()))
    {
        return Err(usage.into());
    }
    let path = o.output.as_deref().ok_or(usage)?;
    if o.bootstrap_source {
        return write_file(path, SOURCE.as_bytes(), false);
    }
    if o.target.is_some() {
        return product(o, SOURCE, "compile")?
            .ok_or_else(|| format!("unsupported bootstrap target {}", target(o)));
    }
    let input: Vec<_> = std::iter::once(7)
        .chain("compile".bytes().chain(COMPILER.bytes()).map(u32::from))
        .collect();
    let bytes = bytes(generated::kernel_wasm(&input))?;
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
        let written = write_file(path, &bytes, false)?;
        return Ok(format!("{verdict}\n{written}"));
    }
    write_file(path, &bytes, false)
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
