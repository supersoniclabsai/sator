use super::*;
use std::fmt::Write;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

struct Work(PathBuf);

impl Work {
    fn run(&self, cmd: &str, args: &[&str]) -> Vec<u8> {
        let status = Command::new(cmd)
            .args(args)
            .current_dir(&self.0)
            .output()
            .unwrap();
        assert!(
            status.status.success(),
            "{cmd} {args:?} {:?}\n{}",
            status.status,
            String::from_utf8_lossy(&status.stderr)
        );
        status.stdout
    }
}

impl Drop for Work {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn verify_native(f: &Function) {
    let data: Vec<_> = f
        .inputs()
        .iter()
        .enumerate()
        .map(|(i, (_, s))| values(s.len(), 100 + i as u32))
        .collect();
    let tensors: Vec<_> = data.iter().map(Vec::as_slice).collect();
    let expected = f.run(&tensors).unwrap();
    verify_words(f, &data, &bits(&expected));
}

pub(super) fn verify_words(f: &Function, data: &[Vec<f32>], expected: &[u32]) {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let work =
        Work(std::env::temp_dir().join(format!("sator-tensor-{}-{nonce}", std::process::id())));
    fs::create_dir(&work.0).unwrap();
    let mut src = f.emit_c().unwrap();
    src.push_str("#include <stdio.h>\nint main(void) {\n");
    for (i, input) in data.iter().enumerate() {
        write!(src, "const uint32_t b{i}[] = {{").unwrap();
        for x in input {
            write!(src, "0x{:08x}u,", x.to_bits()).unwrap();
        }
        writeln!(
            src,
            "}};\nfloat x{i}[{}]; memcpy(x{i}, b{i}, sizeof(b{i}));",
            input.len()
        )
        .unwrap();
    }
    let n = data.len();
    let m = f.output().len();
    let length = f.workspace_len();
    let args = (0..n)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let counts = data
        .iter()
        .map(|v| v.len().to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let name = f.name();
    writeln!(
        src,
        r#"
    float result[{m}], scratch[{}];
    const float *args[] = {{{args}}};
    size_t lengths[] = {{{counts}}};
    if (st_tensor_{name}(args, lengths, {n}, x0, {m}, scratch, {length}) != -2) return 1;
    if (st_tensor_{name}(args, lengths, {n}, result, {m}-1, scratch, {length}) != -1) return 2;
    if (st_tensor_{name}(args, lengths, {n}, result, {m}, scratch, {length}) != 0) return 3;
    for (unsigned i = 0; i < {m}; ++i) {{
        uint32_t word;
        memcpy(&word, &result[i], sizeof(word));
        for (unsigned b = 0; b < 32; b += 8)
            if (putchar((int)((word >> b) & 255u)) == EOF) return 4;
    }}
    return 0;
}}"#,
        length.max(1)
    )
    .unwrap();
    fs::write(work.0.join("layer.c"), src).unwrap();
    work.run(
        "cc",
        &[
            "-std=c11",
            "-O3",
            "-fno-fast-math",
            "-ffp-contract=off",
            "-Werror",
            "-Wall",
            "-Wextra",
            "layer.c",
            "-o",
            "check",
        ],
    );
    let bytes = work.run("./check", &[]);
    let rust: Vec<_> = expected.iter().flat_map(|v| v.to_le_bytes()).collect();
    assert_eq!(bytes, rust);
    if std::env::var_os("ST_TEST_CUDA").is_some() {
        fs::write(work.0.join("layer.cu"), f.emit_cuda().unwrap()).unwrap();
        for (flag, target) in [("-c", "layer.o"), ("-ptx", "layer.ptx")] {
            work.run(
                "nvcc",
                &[
                    "-arch=sm_80",
                    "--ftz=false",
                    "--fmad=false",
                    "-O3",
                    flag,
                    "layer.cu",
                    "-o",
                    target,
                ],
            );
        }
        let ptx = fs::read_to_string(work.0.join("layer.ptx")).unwrap();
        assert!(ptx.contains(".entry"));
        assert!(!ptx.contains(".ftz"));
        assert!(!ptx.contains("fma."));
        if f.kernels.iter().any(|k| matches!(k.op, Op::Matmul(..))) {
            assert!(ptx.contains("bar.sync"));
        }
    }
}

#[test]
fn native_abi_checks_and_bitwise_differential() {
    verify_native(&dense(17, 19, 33));
    let m = parse(&[(
        "internal.sator",
        "def loss(a:Tensor(F32,2,1), b:Tensor(F32,1,3)):Tensor(F32,1,1)
        x = add(a,b)
        err = sub(mul(x,x),relu(x))
        sum_rows(sum_cols(transpose(err)))
    end
    def identity(x:Tensor(F32,1,1)):Tensor(F32,1,1)
        x
    end",
    )])
    .unwrap();
    for f in m.functions() {
        verify_native(f);
    }
}
