use super::{Ty, MAX_NAME};

pub(super) const MAX_PARAMS: usize = u64::BITS as usize;

pub(super) trait Signature {
    fn arity(&self) -> usize;
    fn slot(&self, key: &[u8]) -> Option<(usize, Ty)>;
}

pub(super) fn supported(content_type: &str) -> bool {
    let mut parts = content_type.split(';');
    if !parts
        .next()
        .unwrap_or_default()
        .trim()
        .eq_ignore_ascii_case("application/x-www-form-urlencoded")
    {
        return false;
    }
    match parts.next() {
        None => true,
        Some(p) => p.trim().eq_ignore_ascii_case("charset=utf-8") && parts.next().is_none(),
    }
}

fn hex(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

// Valid identifiers, decimal words and Booleans contain neither '%' nor
// '+'. Try the raw slice first. A bare '+' can only decode to a space.
fn decoded<T>(bytes: &[u8], limit: usize, parse: impl Fn(&[u8]) -> Option<T>) -> Option<T> {
    if bytes.len() <= limit {
        if let Some(value) = parse(bytes) {
            return Some(value);
        }
    }
    if !bytes.contains(&b'%') {
        return None;
    }
    let mut out = Vec::with_capacity(bytes.len().min(limit));
    let mut input = bytes.iter().copied();
    while let Some(byte) = input.next() {
        if out.len() == limit {
            return None;
        }
        out.push(match byte {
            b'%' => hex(input.next()?)? * 16 + hex(input.next()?)?,
            b'+' => b' ',
            b => b,
        });
    }
    parse(&out)
}

fn decimal(bytes: &[u8]) -> Option<u32> {
    if bytes.is_empty() {
        return None;
    }
    bytes.iter().try_fold(0u32, |v, &b| {
        if !b.is_ascii_digit() {
            return None;
        }
        v.checked_mul(10)?.checked_add((b - b'0').into())
    })
}

pub(super) fn bind<'a>(
    params: &impl Signature,
    fields: &[u8],
    storage: &'a mut [u32; MAX_PARAMS],
) -> Option<&'a [u32]> {
    let args = storage.get_mut(..params.arity())?;
    if fields.is_empty() {
        return args.is_empty().then_some(args);
    }
    let mut seen = 0u64;
    for pair in fields.split(|&b| b == b'&') {
        let split = pair.iter().position(|&b| b == b'=')?;
        let (slot, ty) = decoded(&pair[..split], MAX_NAME, |key| params.slot(key))?;
        let bit = 1u64 << slot;
        if seen & bit != 0 {
            return None;
        }
        let raw = &pair[split + 1..];
        args[slot] = decoded(raw, raw.len(), |value| match (ty, value) {
            (Ty::U32, digits) => decimal(digits),
            (Ty::Bool, b"true") => Some(1),
            (Ty::Bool, b"false") => Some(0),
            _ => None,
        })?;
        seen |= bit;
    }
    // Never shift by the word width. All slots must have been assigned.
    let required = if args.len() == MAX_PARAMS {
        u64::MAX
    } else {
        (1u64 << args.len()) - 1
    };
    (seen == required).then_some(args)
}
