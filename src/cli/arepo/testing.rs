//! Finite SATOR examples. Calls go through the regular run driver and
//! cannot add a definition, law, compiler flag or file argument.
use super::{header, inputs, Files, Options, Result};
use crate::cli::{compile, Session};
use serde_json::json;
use std::collections::{BTreeSet, HashSet};
use std::fmt::Write;
use std::fs;
use std::path::Path;

pub(super) const HELP: &str = "\
sator test [directory | file.sator] [--filter TEXT] [--list] [--fail-fast] [--json]
           [--no-opt] [--verified] [--contract FILE] [--steps N] [--nodes N]

Write examples in tests/*.sator or next to math.sator in math_test.sator.
  test \"double a word\" do
    twice(21) == 42
    twice(2147483648) == 0
  end

Each line calls one entry with literal values. Use [1, 2] for a row of values.
--list prints suite::name without running calls. --filter selects a substring.
--json writes one test report to stdout, including on failed assertions.
A failed call or empty selection returns a nonzero status. Use tenet prove for laws.";

#[derive(Clone, Default)]
pub(in crate::cli) struct Selection {
    pub(in crate::cli) filter: Option<String>,
    pub(in crate::cli) list: bool,
    pub(in crate::cli) fail_fast: bool,
    pub(in crate::cli) json: bool,
}

struct Example {
    line: usize,
    entry: String,
    args: Vec<String>,
    expected: String,
}

struct Case {
    name: String,
    line: usize,
    calls: Vec<Example>,
}

fn literal(token: &str) -> Result<&str> {
    let token = token.trim();
    match token {
        "true" => Ok("1"),
        "false" => Ok("0"),
        _ if decimal(token).is_some() => Ok(token),
        _ => Err(format!("expected a number or Boolean, got '{token}'")),
    }
}

// Compare the printed decimal value exactly. 2 and 2.0 denote the same
// result, but two distinct U64 words must never round to the same float.
fn decimal(text: &str) -> Option<(bool, String, i64)> {
    let negative = text.starts_with('-');
    let body = text.strip_prefix(['+', '-']).unwrap_or(text);
    let (mantissa, exponent) = match body.split_once(['e', 'E']) {
        Some((m, e)) => (m, i64::from(e.parse::<i32>().ok()?)),
        None => (body, 0),
    };
    let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let digits = format!("{whole}{fraction}");
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let digits = digits.trim_start_matches('0');
    if digits.is_empty() {
        return Some((negative, String::new(), 0));
    }
    let significant = digits.trim_end_matches('0');
    let scale = exponent - fraction.len() as i64 + (digits.len() - significant.len()) as i64;
    Some((negative, significant.into(), scale))
}

// Keep decimal words as strings all the way to the entry driver, including
// integers larger than 2^53. A vector is one argument, as in sator run.
fn values(mut input: &str) -> Result<Vec<String>> {
    let mut args = Vec::new();
    while !input.is_empty() {
        if let Some(tail) = input.strip_prefix('[') {
            let (elements, rest) = tail.split_once(']').ok_or("missing ']'")?;
            let row = elements
                .split(',')
                .map(literal)
                .collect::<Result<Vec<_>>>()?;
            args.push(row.join(","));
            input = rest.trim_start();
        } else {
            let end = input.find(',').unwrap_or(input.len());
            args.push(literal(&input[..end])?.to_owned());
            input = &input[end..];
        }
        if !input.is_empty() {
            input = input.strip_prefix(',').ok_or("expected ','")?.trim_start();
            if input.is_empty() {
                return Err("missing value after ','".into());
            }
        }
    }
    Ok(args)
}

fn example(text: &str, line: usize) -> Result<Example> {
    if text.len() > 65536 {
        return Err("example exceeds 64 KiB".into());
    }
    let (call, expected) = text
        .split_once("==")
        .ok_or("expected call(values) == result")?;
    let (entry, params) = call
        .trim_end()
        .strip_suffix(')')
        .and_then(|s| s.split_once('('))
        .ok_or("expected a call such as twice(21)")?;
    let entry = entry.trim_end();
    if !header::identifier(entry) {
        return Err(format!("invalid entry '{entry}'"));
    }
    let mut result = values(expected.trim())?;
    if result.len() != 1 {
        return Err("expected one result value or vector".into());
    }
    Ok(Example {
        line,
        entry: entry.into(),
        args: values(params.trim())?,
        expected: result.remove(0),
    })
}

fn parse(path: &str, text: &str, budget: &mut usize) -> Result<Vec<Case>> {
    let suite = Path::new(path)
        .file_stem()
        .unwrap_or_default()
        .to_string_lossy();
    let mut names = HashSet::new();
    let mut cases = Vec::new();
    let mut lines = text
        .lines()
        .enumerate()
        .map(|(i, raw)| (i + 1, header::line_content(raw)))
        .filter(|(_, line)| !line.is_empty());
    while let Some((start, line)) = lines.next() {
        let label = line
            .strip_prefix("test ")
            .and_then(|s| s.strip_suffix(" do"))
            .and_then(|s| header::quoted(s.trim()).ok())
            .ok_or_else(|| format!("{path}:{start}: expected test \"name\" do"))?;
        if !names.insert(label) {
            return Err(format!("{path}:{start}: duplicate test '{label}'"));
        }
        let mut calls = Vec::new();
        loop {
            let (i, line) = lines
                .next()
                .ok_or_else(|| format!("{path}:{start}: unterminated test '{label}'"))?;
            if line == "end" {
                break;
            }
            *budget = budget
                .checked_sub(1)
                .ok_or("test suite exceeds 4096 calls")?;
            calls.push(example(line, i).map_err(|e| format!("{path}:{i}: {e}"))?);
        }
        if calls.is_empty() {
            return Err(format!("{path}:{start}: empty test '{label}'"));
        }
        cases.push(Case {
            name: format!("{suite}::{label}"),
            line: start,
            calls,
        });
    }
    if cases.is_empty() {
        return Err(format!("{path}: no tests in suite"));
    }
    Ok(cases)
}

pub(super) fn files(input: &Path, local: &Files) -> Result<Vec<String>> {
    let dir = input.parent().ok_or("missing project directory")?;
    let mut paths = BTreeSet::new();
    let tests = dir.join("tests");
    if matches!(
        input.file_name().and_then(|n| n.to_str()),
        Some("sator.sator" | "main.sator")
    ) && inputs::present(&tests)?
    {
        if !fs::symlink_metadata(&tests).is_ok_and(|m| m.file_type().is_dir()) {
            return Err(format!("expected a test directory at {}", tests.display()));
        }
        for file in fs::read_dir(&tests).map_err(|e| format!("{} ({e})", tests.display()))? {
            let p = file.map_err(|e| e.to_string())?.path();
            if p.extension().is_some_and(|s| s == "sator") {
                paths.insert(p);
                if paths.len() > 1024 {
                    return Err("too many test files".into());
                }
            }
        }
    }
    // Only companions of the project's own modules participate. Vendored
    // dependencies cannot introduce cases into their consumer's test run.
    for (name, _) in local {
        let module = Path::new(name);
        let stem = module.file_stem().unwrap_or_default().to_string_lossy();
        let companion = module.with_file_name(format!("{stem}_test.sator"));
        if inputs::present(&companion)? {
            paths.insert(companion);
        }
    }
    if paths.len() > 1024 {
        return Err("too many test files".into());
    }
    paths
        .iter()
        .map(|path| {
            if !fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_file()) {
                return Err(format!(
                    "expected a regular test file at {}",
                    path.display()
                ));
            }
            inputs::utf8(path)
        })
        .collect()
}

pub(super) fn run(
    mut o: Options,
    project: inputs::Sources,
    mut session: Session,
) -> Result<String> {
    let selection = o.tests.as_ref().ok_or("missing test selection")?;
    let paths = files(Path::new(&o.inputs[0]), &project.local)?;
    let sources = project.into_files();
    if paths.is_empty() {
        return Err("no tests found. See 'sator help test' for suite locations".into());
    }
    let mut budget = 4096;
    let mut tests = Vec::new();
    let suites = crate::cli::load(&paths, "sator")?;
    let mut names = HashSet::new();
    for (path, text) in &suites {
        for test in parse(path, text, &mut budget)? {
            if !names.insert(test.name.clone()) {
                return Err(format!("{path}: ambiguous test name '{}'", test.name));
            }
            if selection
                .filter
                .as_ref()
                .is_none_or(|f| test.name.contains(f))
            {
                tests.push((path, test));
            }
        }
    }
    if tests.is_empty() {
        return Err("no tests matched the filter".into());
    }
    if selection.list && !selection.json {
        return Ok(tests
            .iter()
            .map(|(_, t)| t.name.as_str())
            .collect::<Vec<_>>()
            .join("\n"));
    }
    let total = tests.len();
    let (fail_fast, json, list) = (selection.fail_fast, selection.json, selection.list);
    let (mut passed, mut failed) = (0, 0);
    let mut out = format!(
        "running {total} {}\n",
        if total == 1 { "test" } else { "tests" }
    );
    let mut records = Vec::new();
    for (path, test) in tests {
        let (status, diagnostic) = if list {
            ("listed", None)
        } else if failed > 0 && fail_fast {
            ("skipped", None)
        } else {
            match test
                .calls
                .into_iter()
                .try_for_each(|ex| observe(&mut o, &sources, &mut session, path, ex))
            {
                Ok(()) => {
                    passed += 1;
                    ("ok", None)
                }
                Err(error) => {
                    failed += 1;
                    ("failed", Some(error))
                }
            }
        };
        if json {
            records.push(json!({ "name": test.name, "file": path, "line": test.line,
                "status": status, "error": diagnostic }));
        } else {
            let display = if diagnostic.is_some() {
                "FAILED"
            } else {
                status
            };
            writeln!(out, "test {} ... {display}", test.name).unwrap();
            if let Some(message) = diagnostic {
                writeln!(out, "  {message}").unwrap();
            }
        }
    }
    let skipped = total - passed - failed;
    let summary = format!("{passed} passed, {failed} failed, {skipped} skipped");
    if json {
        let mut report = json!({ "format_version": 1, "tests": records });
        if !list {
            report["summary"] = json!({ "passed": passed, "failed": failed, "skipped": skipped });
        }
        out = report.to_string();
        if failed > 0 {
            crate::cli::stdout(&out)?;
            return Err(summary);
        }
    } else {
        out.push_str(&summary);
    }
    if failed > 0 {
        Err(out)
    } else {
        Ok(out)
    }
}

fn observe(
    o: &mut Options,
    sources: &Files,
    session: &mut Session,
    path: &str,
    ex: Example,
) -> Result<()> {
    if o.entry != ex.entry {
        *session = Session {
            contracts: std::mem::take(&mut session.contracts),
            use_antt: session.use_antt,
            ..Session::default()
        };
    }
    o.entry = ex.entry;
    o.explicit_entry = true;
    o.args = ex.args;
    let location = || format!("{path}:{}: {}({})", ex.line, o.entry, o.args.join(", "));
    let observed =
        compile(o.clone(), sources, session).map_err(|e| format!("{}: {e}", location()))?;
    let observed = observed.trim_end().replace('\n', ",");
    if observed != ex.expected
        && !observed
            .split(',')
            .map(decimal)
            .eq(ex.expected.split(',').map(decimal))
    {
        return Err(format!(
            "{}: expected {}, got {observed}",
            location(),
            ex.expected
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::decimal;

    #[test]
    fn examples_preserve_exact_words_and_decimal_scale() {
        assert_eq!(decimal("20"), decimal("2.00e1"));
        assert_eq!(decimal("-0.0020"), decimal("-2e-3"));
        assert_ne!(decimal("-0.0"), decimal("0"));
        assert_ne!(decimal("9007199254740992"), decimal("9007199254740993"));
        for bad in ["--raw", "-o", "e12", ".", "2.0.0", "1e", "NaN"] {
            assert_eq!(decimal(bad), None);
        }
    }
}
