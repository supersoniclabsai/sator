//! One bounded HTTP/1.x request head. Parse delimiters as octets and
//! preserve opaque field values. The transport enforces the 1.1 profile.

#[derive(Clone, Copy, Default)]
pub(super) struct Field<'a> {
    pub name: &'a str,
    pub value: &'a [u8],
}

pub(super) struct Request<'data, 'fields> {
    pub version: u8,
    pub method: &'data str,
    pub target: &'data str,
    pub fields: &'fields [Field<'data>],
}

fn token(data: &[u8]) -> Result<&str, u16> {
    if data.is_empty()
        || !data
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(b))
    {
        return Err(400);
    }
    std::str::from_utf8(data).map_err(|_| 400)
}

fn line<'a>(remaining: &mut &'a [u8]) -> Result<&'a [u8], u16> {
    let end = remaining.iter().position(|&b| b == b'\n').ok_or(400u16)?;
    let (line, rest) = remaining.split_at(end);
    *remaining = &rest[1..];
    line.strip_suffix(b"\r").ok_or(400)
}

fn value(mut bytes: &[u8]) -> Result<&[u8], u16> {
    if bytes.iter().any(|&b| b == 127 || (b < 32 && b != b'\t')) {
        return Err(400);
    }
    while let [b' ' | b'\t', rest @ ..] = bytes {
        bytes = rest;
    }
    while let [rest @ .., b' ' | b'\t'] = bytes {
        bytes = rest;
    }
    Ok(bytes)
}

pub(super) fn request<'data, 'fields>(
    mut data: &'data [u8],
    fields: &'fields mut [Field<'data>],
) -> Result<Request<'data, 'fields>, u16> {
    let mut head = line(&mut data)?.split(|&b| b == b' ');
    let method = token(head.next().ok_or(400u16)?)?;
    let raw = head.next().ok_or(400u16)?;
    if raw.is_empty() || raw.iter().any(|&b| b <= 32 || b == 127) {
        return Err(400);
    }
    let target = std::str::from_utf8(raw).map_err(|_| 400u16)?;
    let version = match head.next() {
        Some(b"HTTP/1.1") => 1,
        Some(b"HTTP/1.0") => 0,
        _ => return Err(400),
    };
    if head.next().is_some() {
        return Err(400);
    }
    let mut count = 0;
    loop {
        let raw = line(&mut data)?;
        if raw.is_empty() {
            break;
        }
        let at = raw.iter().position(|&b| b == b':').ok_or(400u16)?;
        let name = token(&raw[..at])?;
        let value = value(&raw[at + 1..])?;
        *fields.get_mut(count).ok_or(431u16)? = Field { name, value };
        count += 1;
    }
    if !data.is_empty() {
        return Err(400);
    }
    Ok(Request {
        version,
        method,
        target,
        fields: &fields[..count],
    })
}
