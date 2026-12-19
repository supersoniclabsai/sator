// Read a regular file into a single immutable array of widened bytes.
fn read_input(path: std::ffi::OsString) -> Result<Vec<u32>, &'static str> {
    use std::io::Read;
    const LIMIT: u64 = 32 * 1024 * 1024;
    let inspect = "cannot inspect kernel input";
    let regular = "kernel input must be a regular file";
    // Avoid opening a named pipe. Check the handle too, since a path can change.
    if !std::fs::metadata(&path).map_err(|_| inspect)?.is_file() {
        return Err(regular);
    }
    let mut file = std::fs::File::open(path).map_err(|_| "cannot open kernel input")?;
    let info = file.metadata().map_err(|_| inspect)?;
    if !info.is_file() {
        return Err(regular);
    }
    if info.len() > LIMIT {
        return Err("kernel input exceeds 32 MiB");
    }
    let n = usize::try_from(info.len()).map_err(|_| "kernel input length overflow")?;
    let mut words = Vec::new();
    words
        .try_reserve_exact(n)
        .map_err(|_| "cannot allocate kernel input")?;
    let mut buf = [0u8; 32768];
    while words.len() < n {
        let count = (n - words.len()).min(buf.len());
        file.read_exact(&mut buf[..count])
            .map_err(|_| "cannot read kernel input")?;
        words.extend(buf[..count].iter().copied().map(u32::from));
    }
    if file
        .read(&mut buf[..1])
        .map_err(|_| "cannot read kernel input")?
        != 0
    {
        return Err("kernel input length changed");
    }
    Ok(words)
}
