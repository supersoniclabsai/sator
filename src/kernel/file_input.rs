const INPUT_LIMIT: u64 = 32 * 1024 * 1024;

fn open_input(path: std::ffi::OsString) -> Result<std::fs::File, &'static str> {
    let inspect = "cannot inspect kernel input";
    let regular = "kernel input must be a regular file";
    // Avoid opening a named pipe. Check the handle too, since a path can change.
    if !std::fs::metadata(&path).map_err(|_| inspect)?.is_file() {
        return Err(regular);
    }
    let file = std::fs::File::open(path).map_err(|_| "cannot open kernel input")?;
    if !file.metadata().map_err(|_| inspect)?.is_file() {
        return Err(regular);
    }
    Ok(file)
}

fn read_input<T: From<u8>>(path: std::ffi::OsString) -> Result<Vec<T>, &'static str> {
    use std::io::Read;
    let mut file = open_input(path)?;
    let len = file
        .metadata()
        .map_err(|_| "cannot inspect kernel input")?
        .len();
    if len > INPUT_LIMIT {
        return Err("kernel input exceeds 32 MiB");
    }
    let n = usize::try_from(len).map_err(|_| "kernel input length overflow")?;
    let mut words = Vec::new();
    words
        .try_reserve_exact(n)
        .map_err(|_| "cannot allocate kernel input")?;
    let mut buf = [0u8; 32768];
    while words.len() < n {
        let count = (n - words.len()).min(buf.len());
        file.read_exact(&mut buf[..count])
            .map_err(|_| "cannot read kernel input")?;
        words.extend(buf[..count].iter().copied().map(T::from));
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

fn read_window(input: &std::sync::Mutex<std::fs::File>, off: u64, n: u32) -> Vec<u8> {
    use std::io::{Read, Seek, SeekFrom, Write};
    let read = || -> Result<Vec<u8>, &'static str> {
        if u64::from(n) > INPUT_LIMIT {
            return Err("kernel window exceeds 32 MiB");
        }
        // ROTAS workers sharing one handle must not move each other's cursor.
        let mut file = input.lock().map_err(|_| "cannot lock kernel input")?;
        let len = file
            .metadata()
            .map_err(|_| "cannot inspect kernel input")?
            .len();
        if off > len || u64::from(n) > len - off {
            return Err("kernel window outside file");
        }
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(n as usize)
            .map_err(|_| "cannot allocate kernel window")?;
        bytes.resize(n as usize, 0);
        file.seek(SeekFrom::Start(off))
            .map_err(|_| "cannot seek kernel input")?;
        file.read_exact(&mut bytes)
            .map_err(|_| "cannot read kernel window")?;
        Ok(bytes)
    };
    read().unwrap_or_else(|msg| {
        let _ = writeln!(std::io::stderr().lock(), "{msg}");
        std::process::exit(1)
    })
}
