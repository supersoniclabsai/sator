// Only the caller can select a destination. The kernel returns data.
enum Output {
    Raw,
    Bytes(Option<std::ffi::OsString>),
}

impl Output {
    fn parse(
        input: &mut std::iter::Peekable<impl Iterator<Item = std::ffi::OsString>>,
    ) -> Result<Self, &'static str> {
        match arg(input)?.as_str() {
            "--raw" => Ok(Self::Raw),
            "--bytes" if input.peek().is_some_and(|s| s == "-o") => {
                input.next();
                let path = input.next().ok_or("missing byte output path")?;
                Ok(Self::Bytes(Some(path)))
            }
            "--bytes" => Ok(Self::Bytes(None)),
            _ => Err("word array result requires --raw or --bytes"),
        }
    }

    fn publish<T: Copy + Into<u32>, const N: usize>(
        self,
        words: &[T],
        encode: impl Fn(&T) -> [u8; N],
    ) -> Result<(), &'static str> {
        let Self::Bytes(path) = self else {
            return write_words(words, encode);
        };
        if words.is_empty() {
            return Err("kernel rejected input with an empty byte result");
        }
        if words.iter().any(|&x| x.into() > u32::from(u8::MAX)) {
            return Err("kernel result outside byte range");
        }
        // Perform all value checks before creating a file or sending a prefix.
        if let Some(path) = path {
            let mut options = std::fs::OpenOptions::new();
            options.write(true).create_new(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                options.mode(0o600);
            }
            let file = options
                .open(path)
                .map_err(|_| "cannot create new byte output")?;
            write_bytes(file, words)
        } else {
            write_bytes(std::io::stdout().lock(), words)
        }
    }
}

fn write_bytes<T: Copy + Into<u32>>(
    mut out: impl std::io::Write,
    words: &[T],
) -> Result<(), &'static str> {
    let mut buf = [0u8; 32768];
    for chunk in words.chunks(buf.len()) {
        for (dst, &x) in buf.iter_mut().zip(chunk) {
            *dst = x.into() as u8;
        }
        out.write_all(&buf[..chunk.len()])
            .map_err(|_| "cannot write kernel result")?;
    }
    out.flush().map_err(|_| "cannot flush kernel result")
}
