//! The header is declarative and never passed to a command interpreter.
use super::{Plan, Product, Result};
use std::collections::HashSet;

pub(super) fn quoted(s: &str) -> Result<&str> {
    s.strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .filter(|s| !s.is_empty() && !s.contains('"') && !s.chars().any(char::is_control))
        .ok_or_else(|| "expected a nonempty double-quoted string".to_owned())
}

pub(super) fn identifier(s: &str) -> bool {
    s.as_bytes()
        .first()
        .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
        && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn symbol(s: &str) -> Result<&str> {
    s.strip_prefix(':')
        .filter(|s| identifier(s))
        .ok_or_else(|| format!("expected a symbol such as :main, got '{s}'"))
}

fn count(s: &str) -> Result<usize> {
    s.parse::<usize>()
        .ok()
        .filter(|n| *n > 0 && s.bytes().all(|b| b.is_ascii_digit()))
        .ok_or_else(|| "expected a positive decimal count".to_owned())
}

pub(super) fn version(s: &str) -> Result<&str> {
    let mut parts = s.split('.');
    if !(0..3).all(|_| {
        parts.next().is_some_and(|s| {
            s.bytes().all(|b| b.is_ascii_digit())
                && (s == "0" || !s.starts_with('0'))
                && s.parse::<u64>().is_ok()
        })
    }) || parts.next().is_some()
    {
        return Err("expected a numeric version such as \"0.1.0\"".into());
    }
    Ok(s)
}

fn directive(plan: &mut Plan, key: &str, value: &str) -> Result<()> {
    match key {
        "name" => plan.name = Some(quoted(value)?.to_owned()),
        "source" => plan.source = Some(quoted(value)?.to_owned()),
        "version" => plan.version = Some(version(quoted(value)?)?.to_owned()),
        "entry" => plan.entry = Some(symbol(value)?.to_owned()),
        "gpu" => {
            let sm = symbol(value)?
                .strip_prefix("sm_")
                .filter(|n| !n.starts_with('0') && n.bytes().all(|b| b.is_ascii_digit()))
                .and_then(|n| n.parse::<u8>().ok())
                .filter(|n| *n >= 70)
                .ok_or("expected a GPU architecture such as :sm_75")?;
            plan.gpu = Some(sm);
        }
        "target" => {
            let target = symbol(value)?.replace('_', "-");
            if !matches!(
                target.as_str(),
                "host"
                    | "linux-x64"
                    | "windows-x64"
                    | "macos-x64"
                    | "macos-arm64"
                    | "wasm"
                    | "cuda"
            ) {
                return Err(format!("unsupported target '{value}'"));
            }
            plan.target = Some(target);
        }
        "emit" => {
            for word in value.split(',') {
                let kind = Product::parse(symbol(word.trim())?)?;
                if plan.products.contains(&kind) {
                    return Err(format!("duplicate product '{}'", word.trim()));
                }
                plan.products.push(kind);
            }
        }
        "link" => plan.links.push(quoted(value)?.to_owned()),
        "contract" => plan.contracts.push(quoted(value)?.to_owned()),
        "verify" if value.is_empty() => plan.verify = true,
        "optimize" => {
            plan.no_opt = !value
                .parse::<bool>()
                .map_err(|_| "expected true or false")?
        }
        "steps" => plan.steps = Some(count(value)?),
        "nodes" => plan.nodes = Some(count(value)?),
        "workers" => plan.workers = Some(count(value)?),
        "bind" => {
            let address = quoted(value)?;
            address
                .parse::<std::net::SocketAddr>()
                .map_err(|_| "expected a numeric address and port")?;
            plan.bind = Some(address.to_owned());
        }
        _ => return Err(format!("invalid build directive '{key}'")),
    }
    Ok(())
}

pub(super) fn line_content(raw: &str) -> &str {
    let mut in_string = false;
    for (i, c) in raw.char_indices() {
        if c == '"' {
            in_string = !in_string;
        }
        if c == '#' && !in_string {
            return raw[..i].trim();
        }
    }
    raw.trim()
}

/// Strip only the header and retain the input coordinates for diagnostics.
pub(super) fn extract(
    name: &str,
    input: &mut String,
    root: bool,
    plan: &mut Plan,
) -> Result<Vec<String>> {
    let mut required = Vec::new();
    let mut block = None;
    let mut declared = false;
    let mut seen = HashSet::new();
    let mut consumed = 0;
    for (i, raw) in input.split_inclusive('\n').enumerate() {
        let line = line_content(raw);
        let (key, value) = line
            .split_once(char::is_whitespace)
            .map_or((line, ""), |(k, v)| (k, v.trim()));
        let error = |s: &str| format!("{name}:{}: {s}", i + 1);
        if line.is_empty() {
            // Keep leading comments and blank lines aligned with the original.
        } else if block.is_some() {
            if line == "end" {
                block = None;
            } else {
                if !matches!(key, "link" | "contract" | "emit") && !seen.insert(key) {
                    return Err(error(&format!("duplicate build directive '{key}'")));
                }
                directive(plan, key, value).map_err(|e| error(&e))?;
            }
        } else if key == "require" {
            required.push(quoted(value).map_err(|e| error(&e))?.to_owned());
        } else if key == "dependency" {
            if !root {
                return Err(error("declare package dependencies in sator.sator"));
            }
            let pin = super::dependencies::Pin::parse(value).map_err(|e| error(&e))?;
            if plan.dependencies.len() >= 1024 {
                return Err(error("too many package dependencies"));
            }
            if plan
                .dependencies
                .iter()
                .any(|p| p.name.eq_ignore_ascii_case(&pin.name))
            {
                return Err(error(&format!("duplicate dependency '{}'", pin.name)));
            }
            plan.dependencies.push(pin);
        } else if key == "build" {
            if !root {
                return Err(error("only the root module can declare a build"));
            }
            if declared {
                return Err(error("duplicate build block"));
            }
            if value != "do" {
                return Err(error("expected 'build do'"));
            }
            block = Some(i + 1);
            declared = true;
            plan.declared = true;
        } else {
            break;
        }
        consumed += raw.len();
    }
    if let Some(line) = block {
        return Err(format!("{name}:{line}: unterminated build block"));
    }
    if declared || !required.is_empty() || (root && !plan.dependencies.is_empty()) {
        let spaces: String = input[..consumed]
            .chars()
            .map(|c| if c == '\n' { '\n' } else { ' ' })
            .collect();
        input.replace_range(..consumed, &spaces);
    }
    Ok(required)
}
