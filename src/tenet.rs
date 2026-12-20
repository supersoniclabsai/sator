//! Translate closed, typed schedules to Lean data, never to user-supplied
//! Lean syntax. Prove the unfused law and its preservation under fusion.
use crate::ir::{Function, Inst, Op, Program, Ty};
use crate::mir;
use std::fmt::Write as _;

mod backends;
pub mod indexed;
mod laws;
mod request;
pub use backends::{backends, backends_with_registers, Translations};

pub(crate) use request::append_module;
pub use request::Obligations;

pub(crate) fn op_name(op: Op) -> &'static str {
    match op {
        Op::Add => "add",
        Op::Sub => "sub",
        Op::Mul => "mul",
        Op::And => "band",
        Op::Or => "bor",
        Op::Xor => "bxor",
        Op::Lt => "lt",
        Op::Le => "le",
        Op::Gt => "gt",
        Op::Ge => "ge",
        Op::Eq => "eq",
        Op::Ne => "ne",
    }
}

fn body(text: &mut String, id: &str, f: &Function) -> Result<(), String> {
    f.types(&Program::default())?;
    let _ = write!(text, "def {id} : Body := ⟨{}, [", f.params.len());
    for (i, inst) in f.body.iter().enumerate() {
        if i != 0 {
            text.push_str(", ");
        }
        match *inst {
            Inst::Word(v) => write!(text, ".word {v}"),
            Inst::Bit(b) => write!(text, ".boolean {b}"),
            Inst::Binary(op, a, b) => write!(text, ".binary .{} {a} {b}", op_name(op)),
            Inst::Select(c, a, b) => write!(text, ".select {c} {a} {b}"),
            Inst::Call(..) => return Err("unresolved call in proof".into()),
        }
        .expect("writing to String");
    }
    let _ = writeln!(text, "], {}⟩", f.result);
    Ok(())
}

fn arithmetic_modules(text: &mut String) {
    for module in [
        include_str!("../proof/Inference.lean"),
        include_str!("../proof/ArithmeticMasks.lean"),
        include_str!("../proof/ArithmeticRewrite.lean"),
    ] {
        append_module(text, module);
    }
}

fn masked_arithmetic(f: &Function) -> bool {
    let (mut and, mut or, mut arithmetic, mut comparison, mut literal) =
        (false, false, false, false, false);
    for i in &f.body {
        match i {
            Inst::Word(_) | Inst::Bit(_) => literal = true,
            Inst::Binary(Op::And, ..) => and = true,
            Inst::Binary(Op::Or, ..) => or = true,
            Inst::Binary(Op::Add | Op::Sub | Op::Mul, ..) => arithmetic = true,
            Inst::Binary(Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge, ..) => {
                comparison = true;
            }
            _ => {}
        }
    }
    and && (arithmetic || comparison) || or && literal
}

/// Only enable the mask lemmas for symbolic goals that can use them.
/// Each mask bound must be discharged by kernel reduction.
fn symbolic(text: &mut String, a: &str, b: &str, masks: bool) {
    let simp = if masks {
        "simp (disch := decide)"
    } else {
        "simp"
    };
    let _ = write!(
        text,
        "  {simp} [result, {a}, {b}, execute, put, run, Op.eval, bit"
    );
    if masks {
        for lemma in [
            "mask",
            "mask_zero",
            "or_covered",
            "or_covering",
            "or_left",
            "or_right",
            "xor_left",
            "xor_right",
            "lt_right",
            "le_right",
            "ne_right",
            "ne_left",
            "not_lt_left",
            "not_le_left",
        ] {
            let _ = write!(text, ", Sator.ArithmeticRewrite.{lemma}");
        }
    }
    text.push_str("] <;> grind\n");
}

pub fn obligations(p: &Program) -> Result<Obligations, String> {
    p.validate()?;
    if p.laws.is_empty() {
        return Err("no laws to prove".into());
    }
    if p.laws.len() > 1024 {
        return Err("proof obligation count exceeds 1024".into());
    }
    let mut text = String::new();
    let mut tables = false;
    let mut arithmetic = false;
    text.push_str("open Sator.Core Sator.Laws\nset_option linter.unusedSimpArgs false\n");
    let mut audits = Vec::new();
    let mut names = Vec::new();
    let mut remaining = 8192usize;
    for (i, law) in p.laws.iter().enumerate() {
        let plain = mir::lower(p, law, false)?;
        let fast = mir::lower(p, law, true)?;
        let cost = plain.params.len() + plain.body.len() + fast.body.len();
        remaining = remaining
            .checked_sub(cost)
            .ok_or("proof size limit exceeded")?;
        if cost > 512 {
            return Err(format!("law {} exceeds Lean expansion limit", law.name));
        }
        let a = format!("stSource{i}");
        let b = format!("stFused{i}");
        body(&mut text, &a, &plain)?;
        body(&mut text, &b, &fast)?;
        names.push(law.name.clone());
        let vars = laws::variables(&plain);
        if let Some(domain) = laws::Domain::infer(&plain, &fast) {
            tables = true;
            domain.law(&mut text, i, &vars, &plain, &fast)?;
            for id in [format!("stLaw{i}"), format!("stPreserved{i}")] {
                let _ = writeln!(text, "#print axioms {id}");
                audits.push(id);
            }
            continue;
        }
        let masks = masked_arithmetic(&plain);
        arithmetic |= masks;
        for (id, rhs) in [
            (format!("stLaw{i}"), "1".into()),
            (format!("stPreserved{i}"), format!("result {b} ρ")),
        ] {
            let _ = writeln!(text, "theorem {id} {vars} : result {a} ρ = {rhs} := by");
            symbolic(&mut text, &a, &b, masks);
            let _ = writeln!(text, "#print axioms {id}");
            audits.push(id);
        }
    }
    let mut script = String::from("import Std\n");
    append_module(&mut script, include_str!("../proof/Core.lean"));
    append_module(&mut script, include_str!("../proof/Laws.lean"));
    if arithmetic {
        arithmetic_modules(&mut script);
    }
    if tables {
        append_module(&mut script, laws::MODEL);
    }
    if arithmetic {
        script.push_str("open scoped Sator.ArithmeticRewrite\n");
    }
    script.push_str(&text);
    Ok(Obligations {
        text: script,
        names,
        audits,
    })
}

pub(crate) fn kernel_wasm_model() -> String {
    let mut model = String::from("import Std\n");
    for file in [
        include_str!("../proof/Core.lean"),
        include_str!("../proof/Laws.lean"),
        include_str!("../proof/Binary64.lean"),
        include_str!("../proof/Soft64.lean"),
        include_str!("../proof/VerifySource.lean"),
        include_str!("../proof/FloatSource.lean"),
        include_str!("../proof/Target.lean"),
        include_str!("../proof/Wasm.lean"),
        include_str!("../proof/WasmBytes.lean"),
    ] {
        append_module(&mut model, file);
    }
    append_kernel_modules(&mut model);
    model
}

fn append_kernel_modules(model: &mut String) {
    for file in [
        include_str!("../proof/KernelSource.lean"),
        include_str!("../proof/KernelWasm.lean"),
        include_str!("../proof/KernelMachine.lean"),
        include_str!("../proof/KernelAddress.lean"),
        include_str!("../proof/KernelHeap.lean"),
        include_str!("../proof/KernelFill.lean"),
        include_str!("../proof/KernelStore.lean"),
        include_str!("../proof/KernelLinear.lean"),
        include_str!("../proof/KernelLinearABI.lean"),
        include_str!("../proof/KernelLinearBounds.lean"),
        include_str!("../proof/KernelDecode.lean"),
        include_str!("../proof/KernelReplay.lean"),
        include_str!("../proof/KernelInvocation.lean"),
        include_str!("../proof/KernelCompiler.lean"),
        include_str!("../proof/KernelLinearBytes.lean"),
    ] {
        append_module(model, file);
    }
}

pub(crate) fn unified_model() -> String {
    let mut model = kernel_wasm_model();
    append_opera_modules(&mut model);
    model
}

fn append_opera_modules(model: &mut String) {
    for file in [
        include_str!("../proof/OperaWasm.lean"),
        include_str!("../proof/OperaTypes.lean"),
        include_str!("../proof/OperaPipeline.lean"),
        include_str!("../proof/OperaRebuild.lean"),
        include_str!("../proof/OperaTrace.lean"),
        include_str!("../proof/OperaPortable.lean"),
        include_str!("../proof/OperaFiles.lean"),
    ] {
        append_module(model, file);
    }
}

pub(crate) fn float_model() -> String {
    let mut model = String::from("import Std\n");
    for file in [
        include_str!("../proof/Core.lean"),
        include_str!("../proof/Laws.lean"),
        include_str!("../proof/Binary64.lean"),
        include_str!("../proof/Soft64.lean"),
        include_str!("../proof/VerifySource.lean"),
        include_str!("../proof/FloatSource.lean"),
        include_str!("../proof/Target.lean"),
        include_str!("../proof/Wasm.lean"),
        include_str!("../proof/WasmBytes.lean"),
    ] {
        append_module(&mut model, file);
    }
    append_float_modules(&mut model);
    model
}

pub(crate) fn portable_model() -> String {
    let mut model = unified_model();
    append_float_modules(&mut model);
    for file in [
        include_str!("../proof/OperaAllInputs.lean"),
        include_str!("../proof/OperaReview.lean"),
        include_str!("../proof/OperaReference.lean"),
        include_str!("../proof/OperaLaws64.lean"),
        include_str!("../proof/OperaSlotLaws.lean"),
        include_str!("../proof/OperaSlotReference.lean"),
        include_str!("../proof/FloatAgreement.lean"),
        include_str!("../proof/OperaUnifiedTargets.lean"),
        include_str!("../proof/OperaPortableFloat.lean"),
        include_str!("../proof/OperaCallReview.lean"),
    ] {
        append_module(&mut model, file);
    }
    model
}

pub(crate) fn portable_scalar_model() -> String {
    let mut model = verdict_model();
    for file in [
        include_str!("../proof/Binary64.lean"),
        include_str!("../proof/Soft64.lean"),
        include_str!("../proof/FloatSource.lean"),
    ] {
        append_module(&mut model, file);
    }
    append_kernel_modules(&mut model);
    append_opera_modules(&mut model);
    for file in [
        include_str!("../proof/OperaLinux.lean"),
        include_str!("../proof/OperaAgreement.lean"),
        include_str!("../proof/OperaScalarTargets.lean"),
        include_str!("../proof/OperaPortableScalar.lean"),
        include_str!("../proof/OperaScalarReview.lean"),
    ] {
        append_module(&mut model, file);
    }
    model
}

fn append_float_modules(model: &mut String) {
    for file in [
        include_str!("../proof/FloatEval.lean"),
        include_str!("../proof/FloatArtifact.lean"),
        include_str!("../proof/FloatVerdict.lean"),
        include_str!("../proof/FloatWasm.lean"),
        include_str!("../proof/FloatMachine.lean"),
        include_str!("../proof/FloatSelect.lean"),
        include_str!("../proof/FloatExtrema.lean"),
        include_str!("../proof/FloatChain.lean"),
        include_str!("../proof/FloatChainEval.lean"),
        include_str!("../proof/FloatChainWasm.lean"),
        include_str!("../proof/FloatFormula.lean"),
        include_str!("../proof/FloatFormulaWasm.lean"),
        include_str!("../proof/FloatFormulaStack.lean"),
        include_str!("../proof/FloatPrimitive.lean"),
        include_str!("../proof/FloatPtx.lean"),
        include_str!("../proof/FloatPtxFile.lean"),
        include_str!("../proof/FloatPtxBatch.lean"),
        include_str!("../proof/FloatFormulaPtx.lean"),
        include_str!("../proof/FloatPtxPrimitive.lean"),
        include_str!("../proof/FloatCircuit.lean"),
        include_str!("../proof/FloatCircuitFile.lean"),
        include_str!("../proof/FloatCircuitPrimitive.lean"),
        include_str!("../proof/FloatX86.lean"),
        include_str!("../proof/FloatElf.lean"),
        include_str!("../proof/FloatShift.lean"),
        include_str!("../proof/FloatX86Ops.lean"),
        include_str!("../proof/FloatX86Primitive.lean"),
        include_str!("../proof/FloatLaw.lean"),
        include_str!("../proof/FloatLawCheck.lean"),
        include_str!("../proof/FloatBindings.lean"),
        include_str!("../proof/FloatBindingLaw.lean"),
        include_str!("../proof/FloatSlots.lean"),
        include_str!("../proof/FloatSlotWasm.lean"),
        include_str!("../proof/FloatSlotLaw.lean"),
        include_str!("../proof/FloatSlotStack.lean"),
        include_str!("../proof/FloatSlotDevice.lean"),
        include_str!("../proof/FloatSlotImages.lean"),
        include_str!("../proof/FloatSlotPtx.lean"),
        include_str!("../proof/FloatLawTarget.lean"),
    ] {
        append_module(model, file);
    }
}

/// Only reviewed modules compiled into the verifier. No project imports.
pub(crate) fn verdict_model() -> String {
    let mut model = String::from("import Std\n");
    for module in backends::MODULES {
        append_module(&mut model, module);
    }
    arithmetic_modules(&mut model);
    append_module(&mut model, laws::MODEL);
    append_module(&mut model, include_str!("../proof/VerifySource.lean"));
    append_module(&mut model, include_str!("../proof/Verdict.lean"));
    append_module(&mut model, include_str!("../proof/Bootstrap.lean"));
    append_module(&mut model, include_str!("../proof/Observation.lean"));
    append_module(&mut model, include_str!("../proof/ScalarReplay.lean"));
    model
}

#[cfg(test)]
mod tests {
    use super::request::audit;
    use super::*;

    #[test]
    fn dependency_gate() {
        let names = vec!["stLaw0".to_owned()];
        assert!(audit(
            "'stLaw0' depends on axioms: [propext, Classical.choice, Quot.sound]",
            &names
        )
        .is_ok());
        for log in [
            "",
            "ok",
            "'stLaw0' depends on axioms: [sorryAx]",
            "'stLaw0' depends on axioms: [ofReduceBool]",
            "'stLaw1' does not depend on any axioms",
        ] {
            assert!(audit(log, &names).is_err());
        }
    }

    #[test]
    fn no_source_text_in_lean() {
        let p = crate::hir::parse(&[(
            "test.sator",
            "law malicious(x : Bool)\n# axiom forge : False\nx == x\nend",
        )])
        .unwrap();
        let proof = obligations(&p).unwrap();
        for untrusted in ["malicious", "axiom forge", "test.sator"] {
            assert!(!proof.text.contains(untrusted));
        }
        assert!(obligations(&Program::default()).is_err());
    }
}
