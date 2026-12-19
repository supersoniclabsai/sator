// Native word-vector publication. The caller owns the element count.
fn write_words<T, const N: usize>(
    values: &[T],
    encode: impl Fn(&T) -> [u8; N],
) -> Result<(), &'static str> {
    use std::io::Write;
    let mut bytes = [0u8; 32768];
    let mut output = std::io::stdout().lock();
    for chunk in values.chunks(bytes.len() / N) {
        for (v, dst) in chunk.iter().zip(bytes.chunks_exact_mut(N)) {
            dst.copy_from_slice(&encode(v));
        }
        output
            .write_all(&bytes[..chunk.len() * N])
            .map_err(|_| "cannot write kernel result")?;
    }
    output.flush().map_err(|_| "cannot flush kernel result")
}
