// Entrypoint for the embedded OPERA binary writer. The checked-out compiler
// supplies both paths in a private staging directory.
fn run() -> Result<String, &'static str> {
    let mut args = std::env::args_os().skip(1);
    let input = args.next().ok_or("missing staged input")?;
    let output = args.next().ok_or("missing staged output")?;
    let raw = std::fs::read(input).map_err(|_| "cannot read staged input")?;
    if args.next().is_some() || raw.len() % 4 != 0 || raw.len() > 1 << 20 {
        return Err("invalid staged input");
    }
    let words: Vec<_> = raw.chunks_exact(4)
        .map(|chunk| u32::from_le_bytes(chunk.try_into().unwrap()))
        .collect();
    let bytes: Vec<_> = compile_stage(&words).into_iter()
        .map(|n| u8::try_from(n).map_err(|_| "invalid output byte"))
        .collect::<Result<_, _>>()?;
    if bytes.is_empty() {
        return Err("SATOR backend rejected MIR");
    }
    std::fs::write(output, &bytes).map_err(|_| "cannot write staged output")?;
    Ok(bytes.len().to_string())
}
