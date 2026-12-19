// Entry point for a single native tensor program. The plan, precision
// and matrix dimensions are constants supplied by the compiler.
use runtime::{buffer, execute, reserve, Result};
use std::io::{self, ErrorKind, Read, Write};
use std::process::ExitCode;

const WIDTH: usize = std::mem::size_of::<Real>();
const CHUNK: usize = 8192;

fn raw_input(reader: &mut impl Read, n: usize) -> Result<Vec<Real>> {
    let mut values = reserve(n)?;
    let mut scratch = [0u8; CHUNK];
    while values.len() < n {
        let count = (n - values.len()).min(CHUNK / WIDTH);
        let bytes = &mut scratch[..count * WIDTH];
        reader
            .read_exact(bytes)
            .map_err(|error| match error.kind() {
                ErrorKind::UnexpectedEof => "truncated tensor input",
                _ => "tensor input failed",
            })?;
        for &word in bytes.as_chunks::<WIDTH>().0 {
            values.push(Real::from_le_bytes(word));
        }
    }
    Ok(values)
}

fn eof(reader: &mut impl Read) -> Result<()> {
    loop {
        match reader.read(&mut [0]) {
            Ok(0) => return Ok(()),
            Ok(_) => return Err("trailing tensor input".into()),
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(_) => return Err("tensor input failed".into()),
        }
    }
}

fn csv(arg: &std::ffi::OsStr, name: &str, rows: usize, cols: usize) -> Result<Vec<Real>> {
    let invalid = || format!("invalid {KIND} in {name}");
    let text = arg.to_str().ok_or_else(invalid)?;
    let n = rows * cols;
    // A valid one-character number and a comma need at least two bytes.
    let mut values = reserve(n.min(text.len() / 2 + 1))?;
    let mut count = 0;
    for field in text.split(',') {
        let value = field.trim().parse().map_err(|_| invalid())?;
        if count < n {
            values.push(value);
        }
        count += 1;
    }
    if count != n {
        return Err(format!(
            "{name} needs Tensor({KIND}, {rows}, {cols}), got {count} elements"
        ));
    }
    Ok(values)
}

fn write_result(mut dest: impl Write, result: &[Real], raw: bool) -> io::Result<()> {
    if raw {
        let mut scratch = [0u8; CHUNK];
        for words in result.chunks(CHUNK / WIDTH) {
            let bytes = &mut scratch[..words.len() * WIDTH];
            for (slot, x) in bytes.chunks_exact_mut(WIDTH).zip(words) {
                slot.copy_from_slice(&x.to_le_bytes());
            }
            dest.write_all(bytes)?;
        }
    } else {
        for row in result.chunks_exact(COLS) {
            for (i, value) in row.iter().enumerate() {
                if i > 0 {
                    dest.write_all(b",")?;
                }
                write!(dest, "{value}")?;
            }
            dest.write_all(b"\n")?;
        }
    }
    dest.flush()
}

fn evaluate() -> Result<()> {
    let mut args = std::env::args_os().skip(1).peekable();
    let raw = args.peek().is_some_and(|arg| arg == "--raw");
    if raw && args.len() != 1 {
        return Err("--raw expects no matrix arguments".into());
    }
    if !raw && args.len() != INPUTS.len() {
        return Err(format!("{NAME} expects {} matrices", INPUTS.len()));
    }
    let threads = match std::env::var_os("ROTAS_THREADS") {
        None => 16,
        Some(value) => value
            .to_str()
            .and_then(|s| s.parse::<usize>().ok())
            .filter(|n| (1..=256).contains(n))
            .ok_or("ROTAS_THREADS must be an integer from 1 to 256")?,
    };
    let mut matrices = reserve(INPUTS.len())?;
    if raw {
        let mut input = io::stdin().lock();
        for &(_, rows, cols) in INPUTS {
            matrices.push(raw_input(&mut input, rows * cols)?);
        }
        eof(&mut input)?;
    } else {
        for (arg, &(name, rows, cols)) in args.zip(INPUTS) {
            matrices.push(csv(&arg, name, rows, cols)?);
        }
    }
    let mut inputs = reserve(matrices.len())?;
    inputs.extend(matrices.iter().map(Vec::as_slice));
    let mut output = buffer(OUTPUT)?;
    let mut work = buffer(WORKSPACE)?;
    execute(
        &inputs,
        &mut output,
        &mut work,
        RESULT,
        STEPS.iter().copied(),
        threads,
    )?;
    write_result(io::stdout().lock(), &output, raw).map_err(|_| "tensor output failed".into())
}

fn main() -> ExitCode {
    match evaluate() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            let _ = writeln!(io::stderr().lock(), "{error}");
            ExitCode::FAILURE
        }
    }
}
