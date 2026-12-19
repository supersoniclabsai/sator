// Embedded in the checked executable. Binary blocks always contain complete
// records of one region. See proof/IndexedBytes.lean for the wire order.
const BLOCK_BYTES: usize = 32 * 1024;

fn word(s: &str, width: u8) -> Result<u64> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return Err("invalid unsigned word");
    }
    let v = s.parse::<u64>().map_err(|_| "word exceeding U64")?;
    if width == 32 && v > u64::from(u32::MAX) {
        return Err("word exceeding U32");
    }
    Ok(v)
}

fn field_bytes(width: u8) -> Result<usize> {
    match width {
        32 => Ok(4),
        64 => Ok(8),
        _ => Err("invalid word width"),
    }
}

fn record_bytes<const K: usize>(start: usize, widths: &[u8]) -> Result<usize> {
    if widths.is_empty()
        || widths.len() > 64
        || start.checked_add(widths.len()).is_none_or(|end| end > K)
    {
        return Err("invalid region layout");
    }
    widths
        .iter()
        .try_fold(0, |size, &w| Ok(size + field_bytes(w)?))
}

fn read_bytes(input: &mut impl io::Read, buf: &mut [u8]) -> Result<()> {
    input.read_exact(buf).map_err(|e| match e.kind() {
        io::ErrorKind::UnexpectedEof => "truncated raw input",
        _ => "cannot read",
    })
}

struct Input {
    args: std::iter::Peekable<std::env::ArgsOs>,
    bytes: Option<io::StdinLock<'static>>,
}

impl Input {
    fn open() -> Result<Self> {
        let mut args = std::env::args_os().peekable();
        args.next();
        let bytes = if args.peek().is_some_and(|a| a == "--raw") {
            args.next();
            if args.next().is_some() {
                return Err("--raw expects no arguments");
            }
            Some(io::stdin().lock())
        } else {
            None
        };
        Ok(Self { args, bytes })
    }

    fn raw(&self) -> bool {
        self.bytes.is_some()
    }

    fn argument(&mut self) -> Result<String> {
        self.args
            .next()
            .ok_or("missing argument")?
            .into_string()
            .map_err(|_| "invalid input encoding")
    }

    fn scalar(&mut self, width: u8) -> Result<u64> {
        let size = field_bytes(width)?;
        if let Some(input) = &mut self.bytes {
            let mut buf = [0; 8];
            read_bytes(input, &mut buf[..size])?;
            Ok(u64::from_le_bytes(buf))
        } else {
            word(&self.argument()?, width)
        }
    }

    fn region<const K: usize>(
        &mut self,
        mem: &mut [[u64; K]],
        start: usize,
        widths: &[u8],
    ) -> Result<()> {
        let stride = record_bytes::<K>(start, widths)?;
        let end = start + widths.len();
        if let Some(input) = &mut self.bytes {
            let mut buf = [0; BLOCK_BYTES];
            for rows in mem.chunks_mut(BLOCK_BYTES / stride) {
                let mut data = &mut buf[..rows.len() * stride];
                read_bytes(input, data)?;
                for row in rows {
                    for (dst, &width) in row[start..end].iter_mut().zip(widths) {
                        *dst = if width == 32 {
                            let (word, next) = data
                                .split_first_chunk_mut::<4>()
                                .ok_or("invalid region layout")?;
                            data = next;
                            u32::from_le_bytes(*word).into()
                        } else {
                            let (word, next) = data
                                .split_first_chunk_mut::<8>()
                                .ok_or("invalid region layout")?;
                            data = next;
                            u64::from_le_bytes(*word)
                        };
                    }
                }
            }
        } else {
            let csv = self.argument()?;
            if mem.is_empty() {
                return if csv.is_empty() {
                    Ok(())
                } else {
                    Err("expected empty vector")
                };
            }
            let mut data = csv.split(',');
            for row in mem {
                for (dst, &width) in row[start..end].iter_mut().zip(widths) {
                    *dst = word(data.next().ok_or("short vector")?, width)?;
                }
            }
            if data.next().is_some() {
                return Err("long vector");
            }
        }
        Ok(())
    }

    fn finish(mut self) -> Result<()> {
        if let Some(input) = &mut self.bytes {
            loop {
                match io::Read::read(input, &mut [0]) {
                    Ok(0) => break,
                    Ok(_) => return Err("trailing raw input"),
                    Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                    Err(_) => return Err("cannot read"),
                }
            }
        } else if self.args.next().is_some() {
            return Err("unexpected argument");
        }
        Ok(())
    }
}

fn output_region<const K: usize>(
    out: &mut impl Write,
    raw: bool,
    mem: &[[u64; K]],
    start: usize,
    widths: &[u8],
) -> Result<()> {
    let stride = record_bytes::<K>(start, widths)?;
    let end = start + widths.len();
    if raw {
        let mut buf = [0; BLOCK_BYTES];
        for rows in mem.chunks(BLOCK_BYTES / stride) {
            let mut data = &mut buf[..rows.len() * stride];
            for row in rows {
                for (&v, &width) in row[start..end].iter().zip(widths) {
                    if width == 32 {
                        let (word, next) = data
                            .split_first_chunk_mut::<4>()
                            .ok_or("invalid region layout")?;
                        *word = (v as u32).to_le_bytes();
                        data = next;
                    } else {
                        let (word, next) = data
                            .split_first_chunk_mut::<8>()
                            .ok_or("invalid region layout")?;
                        *word = v.to_le_bytes();
                        data = next;
                    }
                }
            }
            out.write_all(&buf[..rows.len() * stride])
                .map_err(|_| "cannot write")?;
        }
    } else {
        for (i, v) in mem.iter().flat_map(|r| &r[start..end]).enumerate() {
            if i > 0 {
                out.write_all(b",").map_err(|_| "cannot write")?;
            }
            write!(out, "{v}").map_err(|_| "cannot write")?;
        }
        writeln!(out).map_err(|_| "cannot write")?;
    }
    Ok(())
}
