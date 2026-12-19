use super::{Ty, MAX_NAME};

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

fn decode(bytes: &[u8], limit: usize) -> Option<Vec<u8>> {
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
    Some(out)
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

pub(super) fn bind(params: &[(String, Ty)], fields: &[u8]) -> Option<Vec<u32>> {
    if fields.is_empty() {
        return params.is_empty().then(Vec::new);
    }
    let mut args = vec![None; params.len()];
    for pair in fields.split(|&b| b == b'&') {
        let split = pair.iter().position(|&b| b == b'=')?;
        let key = decode(&pair[..split], MAX_NAME)?;
        let slot = params.iter().position(|(name, _)| name.as_bytes() == key)?;
        if args[slot].is_some() {
            return None;
        }
        let raw = decode(&pair[split + 1..], fields.len())?;
        args[slot] = Some(match (params[slot].1, raw.as_slice()) {
            (Ty::U32, digits) => decimal(digits)?,
            (Ty::Bool, b"true") => 1,
            (Ty::Bool, b"false") => 0,
            _ => return None,
        });
    }
    args.into_iter().collect()
}
