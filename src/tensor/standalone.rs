//! Freeze the checked CPU plan and embed the shared executor in one
//! dependency-free Rust translation unit. See proof/TensorNative.lean.

pub(super) mod runtime;
use super::{Element, Function, Result, CANONICAL_NAN64_BITS, CANONICAL_NAN_BITS};
use runtime::{Action, Step, View};
use std::fmt::{self, Display, Formatter, Write};

const MAX_SOURCE: usize = 16 * 1024 * 1024;

struct Source(String);

impl Write for Source {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        if s.len() > MAX_SOURCE - self.0.len() {
            return Err(fmt::Error);
        }
        self.0.try_reserve(s.len()).map_err(|_| fmt::Error)?;
        self.0.push_str(s);
        Ok(())
    }
}

impl Display for View {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "runtime::View {{ id:{}, cols:{}, row_stride:{}, col_stride:{} }}",
            self.id, self.cols, self.row_stride, self.col_stride
        )
    }
}

impl Display for Step {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "runtime::Step {{ output:{}, len:{}, cols:{}, action:runtime::Action::",
            self.output, self.len, self.cols
        )?;
        match self.action {
            Action::Matmul(a, b, bias, activation) => {
                write!(f, "Matmul({a},{b},")?;
                match bias {
                    None => f.write_str("None")?,
                    Some(v) => write!(f, "Some({v})")?,
                }
                write!(f, ",{activation})")?;
            }
            Action::Add(a, b) => write!(f, "Add({a},{b})")?,
            Action::Sub(a, b) => write!(f, "Sub({a},{b})")?,
            Action::Mul(a, b) => write!(f, "Mul({a},{b})")?,
            Action::Relu(a) => write!(f, "Relu({a})")?,
            Action::Transpose(a) => write!(f, "Transpose({a})")?,
            Action::SumRows(a) => write!(f, "SumRows({a})")?,
            Action::SumCols(a) => write!(f, "SumCols({a})")?,
        }
        f.write_str(" }")
    }
}

impl Function {
    /// Emit a standalone CPU program for this checked function. With no
    /// flags, each argument is one matrix of comma-separated numbers.
    /// A lone --raw reads all inputs as contiguous little-endian words
    /// from stdin to EOF and writes the result in the same format.
    pub fn emit_rust(&self) -> Result<String> {
        if self.kernels.len() > 4096 || self.inputs.len() > 4096 {
            return Err("native tensor export exceeds 4096 kernels or parameters".into());
        }
        let mut out = Source(String::new());
        self.write_program(&mut out)
            .map_err(|_| "native tensor source exceeds 16 MiB or cannot be allocated")?;
        Ok(out.0)
    }

    fn write_program(&self, out: &mut Source) -> fmt::Result {
        let result = self.output();
        let scalar = match result.element {
            Element::F32 => "f32",
            Element::F64 => "f64",
        };
        writeln!(out, "#![forbid(unsafe_code)]")?;
        writeln!(out, "type Real = {scalar};")?;
        writeln!(out, "const NAME: &str = {:?};", self.name)?;
        writeln!(out, "const KIND: &str = \"{:?}\";", result.element)?;
        writeln!(out, "const RESULT: usize = {};", self.result)?;
        writeln!(out, "const OUTPUT: usize = {};", result.len())?;
        writeln!(out, "const COLS: usize = {};", result.cols)?;
        writeln!(out, "const WORKSPACE: usize = {};", self.workspace)?;
        writeln!(out, "const CANONICAL_NAN_BITS: u32 = {CANONICAL_NAN_BITS};")?;
        writeln!(
            out,
            "const CANONICAL_NAN64_BITS: u64 = {CANONICAL_NAN64_BITS};"
        )?;

        // Only input labels and the method name appear as quoted strings.
        // Steps refer to numerical producer ids, even for repeated operands.
        writeln!(out, "const INPUTS: &[(&str, usize, usize)] = &[")?;
        for (name, s) in &self.inputs {
            writeln!(out, "({name:?},{},{}),", s.rows, s.cols)?;
        }
        writeln!(out, "];\nconst STEPS: &[runtime::Step] = &[")?;
        for kernel in &self.kernels {
            writeln!(out, "{},", self.step(kernel))?;
        }
        writeln!(out, "];\nmod runtime {{")?;
        out.write_str(include_str!("standalone/runtime.rs"))?;
        writeln!(out, "\n}}")?;
        out.write_str(include_str!("standalone/driver.rs"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn storage_and_source_limits_fail_before_writing() {
        assert_eq!(
            runtime::buffer::<f64>(usize::MAX).unwrap_err(),
            "tensor allocation failed"
        );
        let mut out = Source(String::from("prefix"));
        assert!(out.write_str(&"x".repeat(MAX_SOURCE)).is_err());
        assert_eq!(out.0, "prefix");
    }
}
