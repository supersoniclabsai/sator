//! Pass only bounded data to Lean. The checked Wasm buffer is the one
//! published by the build. Source replay uses a separate parser in Lean.
use super::{Action, Binary, Block, Frame, Function, Result, Step};
use crate::tenet::{append_module, Obligations};
use std::fmt::{self, Write};

pub(crate) struct Review {
    pub(crate) wasm: Vec<u8>,
    pub(crate) proof: Obligations,
}

pub(crate) fn tensor_model() -> String {
    let mut model = String::from("import Std\n");
    for module in [
        include_str!("../../../proof/Binary64.lean"),
        include_str!("../../../proof/Tensor.lean"),
        include_str!("../../../proof/TensorBytes.lean"),
        include_str!("../../../proof/TensorPtx.lean"),
        include_str!("../../../proof/GpuImage.lean"),
        include_str!("../../../proof/TensorDriver.lean"),
        include_str!("../../../proof/Tensor64.lean"),
        include_str!("../../../proof/TensorNative.lean"),
        include_str!("../../../proof/TensorProgram.lean"),
        include_str!("../../../proof/TensorMemory.lean"),
        include_str!("../../../proof/TensorSource.lean"),
        include_str!("../../../proof/Core.lean"),
        include_str!("../../../proof/Target.lean"),
        include_str!("../../../proof/Wasm.lean"),
        include_str!("../../../proof/WasmBytes.lean"),
        include_str!("../../../proof/TensorWasm.lean"),
        include_str!("../../../proof/TensorPortable.lean"),
    ] {
        append_module(&mut model, module);
    }
    model
}

impl fmt::Display for Block {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "⟨{},⟨{},{}⟩⟩",
            self.base, self.shape.rows, self.shape.cols
        )
    }
}

impl fmt::Display for Step {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "⟨{},", self.dst)?;
        match self.action {
            Action::Copy(a) => write!(f, ".copy {a}")?,
            Action::Relu(a) => write!(f, ".relu {a}")?,
            Action::Transpose(a) => write!(f, ".trans {a}")?,
            Action::SumRows(a) => write!(f, ".rows {a}")?,
            Action::SumCols(a) => write!(f, ".cols {a}")?,
            Action::Binary(op, a, b) => {
                let op = match op {
                    Binary::Add => "add",
                    Binary::Sub => "sub",
                    Binary::Mul => "mul",
                };
                write!(f, ".zip .{op} {a} {b}")?;
            }
            Action::Matmul(a, b, bias, activate) => {
                write!(f, ".gemm {a} {b} ")?;
                match bias {
                    Some(x) => write!(f, "(some {x})")?,
                    None => write!(f, "none")?,
                }
                write!(f, " {activate}")?;
            }
        }
        write!(f, "⟩")
    }
}

fn list<T: fmt::Display>(text: &mut String, items: &[T]) {
    text.push('[');
    for (i, x) in items.iter().enumerate() {
        if i != 0 {
            text.push(',');
        }
        let _ = write!(text, "{x}");
    }
    text.push(']');
}

fn literals(text: &mut String, bytes: &[u8]) {
    // Keep long lists shallow during elaboration.
    text.push('[');
    for (i, chunk) in bytes.chunks(256).enumerate() {
        if i != 0 {
            text.push_str(",\n");
        }
        list(text, chunk);
    }
    text.push_str("].flatten");
}

impl Frame<'_> {
    fn obligations(&self, sources: &[(&str, &str)], wasm: &[u8]) -> Result<Obligations> {
        // Keep the cost of elaborating numeric literals and kernel
        // normalization bounded. This limit applies only to certificates.
        if wasm.len() > 65536 {
            return Err("tensor certificate exceeds 64 KiB of Wasm".into());
        }
        let mut text = tensor_model();
        append_module(&mut text, include_str!("../../../proof/TensorReview.lean"));
        text.push_str("set_option maxRecDepth 16384\nset_option maxHeartbeats 10000000\n");
        text.push_str("def stTensorSources : List String := [");
        for (i, (_, src)) in sources.iter().enumerate() {
            if i != 0 {
                text.push_str(",\n");
            }
            text.push('"');
            for b in src.as_bytes() {
                let _ = write!(text, "{b:02x}");
            }
            text.push('"');
        }
        text.push_str("]\ndef stTensorEntry := String.ofList ((");
        literals(&mut text, self.name.as_bytes());
        text.push_str(" : List Nat).map Char.ofNat)\n");
        text.push_str("def stTensorPlan : Sator.TensorMemory.Plan := ⟨");
        text.push_str(if self.output.shape.element.bytes() == 8 {
            "true,"
        } else {
            "false,"
        });
        list(&mut text, &self.inputs);
        text.push_str(",\n");
        list(&mut text, &self.steps);
        text.push_str("⟩\ndef stTensorFile : List Nat := ");
        literals(&mut text, wasm);
        text.push_str(
            r#"
#guard Sator.TensorReview.binding stTensorSources stTensorEntry stTensorPlan
theorem stTensorReview : Sator.TensorReview.Reviewed stTensorPlan stTensorEntry stTensorFile :=
  Sator.TensorReview.reviewed (by decide +kernel) (by decide +kernel)
theorem stTensorSource
    (pass : Sator.TensorReview.binding stTensorSources stTensorEntry stTensorPlan) :
    ∃ sources, stTensorSources.mapM Sator.TensorReview.text = some sources ∧
      Sator.TensorSource.read sources stTensorEntry = .ok stTensorPlan ∧
      Sator.TensorWasm.accept sources stTensorEntry stTensorFile :=
  Sator.TensorReview.binding_sound pass stTensorReview
#print axioms stTensorReview
#print axioms stTensorSource
"#,
        );
        Ok(Obligations {
            text,
            names: vec![self.name.to_owned()],
            audits: vec!["stTensorReview".into(), "stTensorSource".into()],
        })
    }
}

impl Function {
    pub(crate) fn review(&self, sources: &[(&str, &str)]) -> Result<Review> {
        let frame = self.frame()?;
        let wasm = frame.wasm()?;
        let proof = frame.obligations(sources, &wasm)?;
        Ok(Review { wasm, proof })
    }
}
