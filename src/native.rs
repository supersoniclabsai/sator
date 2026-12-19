//! In-process x86-64 assembler. Pure entry points have no host dependencies
//! beyond Linux write/exit or the Windows console API. No executable memory
//! is mapped in the compiler. See proof/Target.lean, X86.lean and Startup.lean.
use crate::ir::{Function, Inst, Op, Program, Ty};

mod image;
mod object;
mod reg;

pub use object::{coff_object, elf_object};
pub(crate) use reg::certificate_body;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Target {
    Linux,
    Windows,
}

#[derive(Default)]
struct Code {
    bytes: Vec<u8>,
    labels: Vec<Option<usize>>,
    rel: Vec<(usize, usize)>,
}

impl Code {
    fn label(&mut self) -> usize {
        let n = self.labels.len();
        self.labels.push(None);
        n
    }
    fn here(&mut self, id: usize) {
        self.labels[id] = Some(self.bytes.len());
    }
    fn add(&mut self, a: &[u8]) {
        self.bytes.extend_from_slice(a);
    }
    fn word(&mut self, n: u32) {
        self.add(&n.to_le_bytes());
    }
    fn branch(&mut self, opcode: &[u8], id: usize) {
        self.add(opcode);
        self.rel.push((self.bytes.len(), id));
        self.word(0);
    }
    fn resolve(mut self) -> Result<Vec<u8>, String> {
        for (pos, id) in self.rel {
            let dest = self.labels[id].ok_or("unresolved machine label")?;
            let delta = i32::try_from(dest as i64 - (pos + 4) as i64)
                .map_err(|_| "branch exceeds rel32 range")?;
            self.bytes[pos..pos + 4].copy_from_slice(&delta.to_le_bytes());
        }
        Ok(self.bytes)
    }

    fn slot(&mut self, opcode: &[u8], i: usize) {
        self.add(opcode);
        self.add(&[0x84, 0x24]);
        self.word(4 * i as u32);
    }

    fn binary(&mut self, op: Op, b: usize) {
        let cc = match op {
            Op::Add => return self.slot(&[0x03], b),
            Op::Sub => return self.slot(&[0x2b], b),
            Op::Mul => return self.slot(&[0x0f, 0xaf], b),
            Op::And => return self.slot(&[0x23], b),
            Op::Or => return self.slot(&[0x0b], b),
            Op::Xor => return self.slot(&[0x33], b),
            Op::Eq => 0x94,
            Op::Ne => 0x95,
            Op::Lt => 0x92,
            Op::Le => 0x96,
            Op::Gt => 0x97,
            Op::Ge => 0x93,
        };
        self.slot(&[0x3b], b);
        self.add(&[0x0f, cc, 0xc0, 0x0f, 0xb6, 0xc0]); // setcc al / movzx eax,al
    }

    fn body(&mut self, f: &Function) -> Result<(), String> {
        if let Some(allocated) = reg::compile(f) {
            self.add(&allocated);
            return Ok(());
        }
        self.stack_body(f)
    }

    /// Emit exactly the accumulator macros in the checked decoder.
    fn stack_body(&mut self, f: &Function) -> Result<(), String> {
        let mut cached = None;
        for (i, inst) in f.body.iter().enumerate() {
            match *inst {
                Inst::Word(x) => {
                    self.add(&[0xb8]);
                    self.word(x);
                }
                Inst::Bit(b) => {
                    self.add(&[0xb8]);
                    self.word(b as u32);
                }
                Inst::Binary(op, a, b) => {
                    // forward_load in proof/Target.lean
                    if cached != Some(a) {
                        self.slot(&[0x8b], a);
                    }
                    self.binary(op, b);
                }
                Inst::Select(c, y, n) => {
                    self.add(&[0x83, 0xbc, 0x24]);
                    self.word(4 * c as u32);
                    self.add(&[1]);
                    self.slot(&[0x8b], y);
                    self.slot(&[0x0f, 0x45], n);
                }
                Inst::Call(..) => return Err("native code requires linked calls".into()),
            }
            let dst = f.params.len() + i;
            self.slot(&[0x89], dst);
            cached = Some(dst);
        }
        if cached != Some(f.result) {
            self.slot(&[0x8b], f.result);
        }
        Ok(())
    }

    // The Windows loader supplies one UTF-16 command line. Skip a quoted
    // executable name, including spaces. Scalar arguments use decimal ASCII.
    fn win_start(&mut self, get_cmd: usize) {
        self.add(&[0x48, 0x83, 0xec, 0x28]); // 32 bytes home + 8 to align
        self.branch(&[0xff, 0x15], get_cmd);
        self.add(&[0x48, 0x83, 0xc4, 0x28, 0x48, 0x89, 0xc6, 0x31, 0xc9]);
        let scan = self.label();
        let advance = self.label();
        let done = self.label();
        self.here(scan);
        self.add(&[0x0f, 0xb7, 0x16, 0x85, 0xd2]); // movzx edx,word [rsi]
        self.branch(&[0x0f, 0x84], done);
        self.add(&[0x83, 0xfa, 0x22]); // quote
        self.branch(&[0x0f, 0x85], advance);
        self.add(&[0x83, 0xf1, 1]);
        self.here(advance);
        self.add(&[0x48, 0x83, 0xc6, 2, 0x85, 0xc9]);
        self.branch(&[0x0f, 0x85], scan);
        self.add(&[0x83, 0xfa, 32]);
        self.branch(&[0x0f, 0x87], scan);
        self.here(done);
    }

    fn win_space(&mut self) {
        let again = self.label();
        let end = self.label();
        self.here(again);
        self.add(&[0x0f, 0xb7, 0x16, 0x85, 0xd2]);
        self.branch(&[0x0f, 0x84], end);
        self.add(&[0x83, 0xfa, 32]);
        self.branch(&[0x0f, 0x87], end);
        self.add(&[0x48, 0x83, 0xc6, 2]);
        self.branch(&[0xe9], again);
        self.here(end);
    }

    fn frame(&mut self, size: usize) {
        // Touch each intervening page for the Windows stack guard.
        if size >= 4096 {
            self.add(&[0xb9]);
            self.word((size / 4096) as u32);
            let probe = self.label();
            self.here(probe);
            self.add(&[
                0x48, 0x81, 0xec, 0, 16, 0, 0, 0xf6, 0x04, 0x24, 0, 0xff, 0xc9,
            ]);
            self.branch(&[0x0f, 0x85], probe);
        }
        self.add(&[0x48, 0x81, 0xec]);
        self.word((size % 4096) as u32);
    }

    fn args(&mut self, f: &Function, windows: bool, bad: usize) {
        if !windows {
            // Linux process entry supplies argc and argv at the original rsp.
            self.add(&[0x48, 0x89, 0xe6]); // mov rsi,rsp
        }
        let size = (4 * (f.params.len() + f.body.len()))
            .max(64)
            .next_multiple_of(16);
        self.frame(size + if windows { 8 } else { 0 });
        if !windows {
            self.add(&[0x48, 0x81, 0x3e]);
            self.word(f.params.len() as u32 + 1);
            self.branch(&[0x0f, 0x85], bad);
            self.add(&[0x48, 0x83, 0xc6, 16]);
        }
        for (i, (_, ty)) in f.params.iter().enumerate() {
            if windows {
                self.win_space();
                self.add(&[0x48, 0x89, 0xf7]); // rdi = rsi
            } else {
                self.add(&[0x48, 0x8b, 0x3e, 0x48, 0x83, 0xc6, 8]); // rdi = *argv++
            }
            let digit = self.label();
            let load = if windows { 0xb7 } else { 0xb6 };
            self.add(&[0x31, 0xc0, 0x0f, load, 0x17, 0x83, 0xea, 48, 0x83, 0xfa, 9]);
            self.branch(&[0x0f, 0x87], bad);
            self.here(digit);
            self.add(&[0x48, 0x6b, 0xc0, 10, 0x48, 0x01, 0xd0]); // rax = 10*rax + rdx
            self.add(&[0x48, 0x89, 0xc1, 0x48, 0xc1, 0xe9, 32]); // check high half
            self.branch(&[0x0f, 0x85], bad);
            self.add(&[0x48, 0x83, 0xc7, if windows { 2 } else { 1 }]);
            self.add(&[0x0f, load, 0x17, 0x83, 0xea, 48, 0x83, 0xfa, 9]);
            self.branch(&[0x0f, 0x86], digit);
            self.add(&[0x83, 0xc2, 48]); // restore terminator
            if windows {
                self.add(&[0x48, 0x89, 0xfe, 0x83, 0xfa, 32]);
                self.branch(&[0x0f, 0x87], bad);
            } else {
                self.branch(&[0x0f, 0x85], bad);
            }
            if *ty == Ty::Bool {
                self.add(&[0x83, 0xf8, 1]);
                self.branch(&[0x0f, 0x87], bad);
            }
            self.slot(&[0x89], i);
        }
        if windows {
            self.win_space();
            self.add(&[0x85, 0xd2]);
            self.branch(&[0x0f, 0x85], bad);
        }
    }

    fn decimal(&mut self) {
        // Convert eax to decimal in [rsp+53,rsp+64). The frame is dead now.
        self.add(&[
            0x48, 0x8d, 0x74, 0x24, 63, 0xc6, 0x06, 10, 0xbf, 1, 0, 0, 0, 0xb9, 10, 0, 0, 0,
        ]);
        let digit = self.label();
        self.here(digit);
        self.add(&[
            0x31, 0xd2, 0xf7, 0xf1, 0x80, 0xc2, 48, 0x48, 0xff, 0xce, 0x88, 0x16,
        ]);
        self.add(&[0xff, 0xc7, 0x85, 0xc0]);
        self.branch(&[0x0f, 0x85], digit);
    }

    fn linux_finish(&mut self, bad: usize) {
        // write(1,rsi,edi). Short writes and I/O errors fail the process.
        self.add(&[0x89, 0xfa, 0xbf, 1, 0, 0, 0, 0xb8, 1, 0, 0, 0, 0x0f, 5]);
        self.add(&[0x31, 0xff, 0x39, 0xd0, 0x40, 0x0f, 0x95, 0xc7]);
        let exit = self.label();
        self.branch(&[0xe9], exit);
        self.here(bad);
        self.add(&[0xbf, 2, 0, 0, 0]);
        self.here(exit);
        self.add(&[0xb8, 60, 0, 0, 0, 0x0f, 5, 0x0f, 0x0b]);
    }

    fn win_finish(&mut self, bad: usize, stdout: usize, write: usize, exit_process: usize) {
        self.add(&[0xb9, 245, 255, 255, 255]); // STD_OUTPUT_HANDLE
        self.branch(&[0xff, 0x15], stdout);
        self.add(&[0x48, 0x89, 0xc1, 0x48, 0x89, 0xf2, 0x41, 0x89, 0xf8]); // handle, buf, len
        self.add(&[0x4c, 0x8d, 0x4c, 0x24, 40]); // lpNumberOfBytesWritten
        self.add(&[0x48, 0xc7, 0x44, 0x24, 32, 0, 0, 0, 0]);
        self.branch(&[0xff, 0x15], write);
        let exit = self.label();
        self.add(&[0xb9, 1, 0, 0, 0, 0x85, 0xc0]);
        self.branch(&[0x0f, 0x84], exit);
        self.add(&[0x39, 0x7c, 0x24, 40]);
        self.branch(&[0x0f, 0x85], exit);
        self.add(&[0x31, 0xc9]);
        self.branch(&[0xe9], exit);
        self.here(bad);
        self.add(&[0xb9, 2, 0, 0, 0]);
        self.here(exit);
        self.branch(&[0xff, 0x15], exit_process);
        self.add(&[0x0f, 0x0b]); // noreturn
    }
}

fn validate(f: &Function) -> Result<(), String> {
    if f.params.len() > 4096 || f.params.len() + f.body.len() > 1 << 20 {
        return Err("native function exceeds frame or parameter limit".into());
    }
    f.types(&Program::default()).map(|_| ())
}

/// The freestanding body assumes the parameters already occupy the bottom
/// slots of an allocated frame. This form is for inspection and validation.
pub fn body(f: &Function) -> Result<Vec<u8>, String> {
    validate(f)?;
    let mut asm = Code::default();
    asm.body(f)?;
    asm.resolve()
}

pub fn stack_body(f: &Function) -> Result<Vec<u8>, String> {
    validate(f)?;
    let mut asm = Code::default();
    asm.stack_body(f)?;
    asm.resolve()
}

pub fn executable(f: &Function, target: Target) -> Result<Vec<u8>, String> {
    executable_with_registers(f, target, true)
}

pub fn executable_with_registers(
    f: &Function,
    target: Target,
    registers: bool,
) -> Result<Vec<u8>, String> {
    image_and_body(f, target, registers).map(|(bytes, _)| bytes)
}

/// Record the actual code boundaries before relocation so the verification
/// path can extract and compare the payload that will be written to disk.
pub(crate) fn image_and_body(
    f: &Function,
    target: Target,
    registers: bool,
) -> Result<(Vec<u8>, std::ops::Range<usize>), String> {
    validate(f)?;
    let mut a = Code::default();
    let bad = a.label();
    let imports = [a.label(), a.label(), a.label(), a.label()];
    let windows = target == Target::Windows;
    if windows {
        a.win_start(imports[0]);
    }
    a.args(f, windows, bad);
    let begin = a.bytes.len();
    if registers {
        a.body(f)?;
    } else {
        a.stack_body(f)?;
    }
    let end = a.bytes.len();
    a.decimal();
    if windows {
        a.win_finish(bad, imports[1], imports[2], imports[3]);
        let next = a.bytes.len().next_multiple_of(4096);
        for (i, id) in imports.iter().enumerate() {
            a.labels[*id] = Some(next + image::IAT + 8 * i);
        }
        let image = image::pe(a.resolve()?);
        let offset =
            u32::from_le_bytes(image[412..416].try_into().expect("PE section header")) as usize;
        Ok((image, offset + begin..offset + end))
    } else {
        a.linux_finish(bad);
        let image = image::elf(a.resolve()?);
        let offset = u64::from_le_bytes(image[24..32].try_into().expect("ELF entry")) as usize;
        Ok((image, offset + begin..offset + end))
    }
}
