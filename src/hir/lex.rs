//! Byte-oriented tokenization. Only comments may contain non-ASCII text.

use super::Result;

#[derive(Clone, Copy)]
pub(crate) struct Source<'a> {
    pub file: &'a str,
    pub text: &'a str,
}

impl Source<'_> {
    pub(crate) fn error(self, pos: usize, message: impl std::fmt::Display) -> String {
        let before = &self.text[..pos];
        let line = 1 + before.bytes().filter(|&b| b == b'\n').count();
        let column = 1 + before.rsplit('\n').next().unwrap_or("").chars().count();
        format!("{}:{line}:{column}: {message}", self.file)
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Token<'a> {
    pub pos: usize,
    pub text: &'a str,
}

impl Token<'_> {
    pub(crate) fn is_name(self) -> bool {
        matches!(
            self.text.as_bytes().first(),
            Some(b'a'..=b'z' | b'A'..=b'Z' | b'_')
        ) && !matches!(
            self.text,
            "def" | "law" | "extern" | "if" | "else" | "end" | "true" | "false" | "U32" | "Bool"
        )
    }
}

pub(crate) fn lex<'a>(source: Source<'a>, remaining: &mut usize) -> Result<Vec<Token<'a>>> {
    tokenize(source, remaining, false)
}

pub(crate) fn kernel_tokens<'a>(
    source: Source<'a>,
    remaining: &mut usize,
) -> Result<Vec<Token<'a>>> {
    tokenize(source, remaining, true)
}

fn tokenize<'a>(source: Source<'a>, remaining: &mut usize, kernel: bool) -> Result<Vec<Token<'a>>> {
    let bytes = source.text.as_bytes();
    let mut tokens = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let pos = at;
        let first = bytes[at];
        at += 1;
        let text = match first {
            b' ' | b'\t' => continue,
            b'#' => {
                while at < bytes.len() && bytes[at] != b'\n' {
                    at += 1;
                }
                continue;
            }
            b'\r' if bytes.get(at) == Some(&b'\n') => {
                at += 1;
                "\n"
            }
            b'a'..=b'z' | b'A'..=b'Z' | b'_' | b'0'..=b'9' => {
                while at < bytes.len() && (bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_') {
                    at += 1;
                }
                &source.text[pos..at]
            }
            b'=' | b'!' | b'<' | b'>' if bytes.get(at) == Some(&b'=') => {
                at += 1;
                &source.text[pos..at]
            }
            b'"' if kernel => {
                while let Some(&c) = bytes.get(at) {
                    if c == b'"' {
                        break;
                    }
                    if !(32..=126).contains(&c) || c == b'\\' || at - pos > 4 {
                        return Err(source.error(pos, "expected one to four printable ASCII bytes"));
                    }
                    at += 1;
                }
                if at == pos + 1 || bytes.get(at) != Some(&b'"') {
                    return Err(source.error(pos, "empty or unterminated packed word"));
                }
                at += 1;
                &source.text[pos..at]
            }
            b'.' if kernel && bytes[at..].starts_with(b"..") => {
                at += 2;
                "..."
            }
            b'&' | b'|' if kernel && bytes.get(at) == Some(&first) => {
                at += 1;
                &source.text[pos..at]
            }
            b'[' | b']' | b'%' | b'~' | b'!' if kernel => &source.text[pos..at],
            b'<' | b'>' if bytes.get(at) == Some(&first) => {
                at += 1;
                &source.text[pos..at]
            }
            b'-' if bytes.get(at) == Some(&b'>') => {
                at += 1;
                "->"
            }
            b'\n' | b'(' | b')' | b',' | b':' | b'=' | b'<' | b'>' | b'+' | b'-' | b'*' | b'&'
            | b'|' | b'^' | b'/' | b'.' => &source.text[pos..at],
            _ => return Err(source.error(pos, "unexpected character in source")),
        };
        *remaining = remaining
            .checked_sub(1)
            .ok_or_else(|| source.error(pos, "token limit exceeded"))?;
        tokens.push(Token { pos, text });
    }
    Ok(tokens)
}

#[derive(Clone, Copy)]
pub(crate) struct Cursor<'a> {
    pub source: Source<'a>,
    pub tokens: &'a [Token<'a>],
}

impl<'a> Cursor<'a> {
    pub(crate) fn peek(&self) -> Token<'a> {
        self.tokens.first().copied().unwrap_or(Token {
            pos: self.source.text.len(),
            text: "",
        })
    }

    pub(crate) fn next(&mut self) -> Token<'a> {
        if let Some((&head, tail)) = self.tokens.split_first() {
            self.tokens = tail;
            head
        } else {
            self.peek()
        }
    }

    pub(crate) fn take(&mut self, text: &str) -> bool {
        if self.peek().text == text {
            self.next();
            true
        } else {
            false
        }
    }

    pub(crate) fn fail<T>(&self, message: impl std::fmt::Display) -> Result<T> {
        Err(self.source.error(self.peek().pos, message))
    }

    pub(crate) fn require(&mut self, text: &str) -> Result<()> {
        if self.take(text) {
            Ok(())
        } else {
            self.fail(format_args!("expected '{text}'"))
        }
    }

    pub(crate) fn name(&mut self) -> Result<Token<'a>> {
        if !self.peek().is_name() {
            return self.fail("expected an identifier");
        }
        Ok(self.next())
    }

    pub(crate) fn skip_lines(&mut self) {
        while self.take("\n") {}
    }

    pub(crate) fn newline(&mut self) -> Result<()> {
        if !self.take("\n") {
            return self.fail("expected a line break");
        }
        self.skip_lines();
        Ok(())
    }
}
