//! Inspect large Wasm32 frames without instantiating their linear memory.
//! The optional Node check executes small frames and compares raw bytes.
pub mod support;

use sator::tensor::{parse, Function, Module};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::fs;
use std::process::Command;

fn method(src: &str) -> Module {
    parse(&[("method.sator", src)]).unwrap()
}

// Read only the section structure, constants and aliases needed by these tests.
// Interpret a signed i32 constant as an unsigned address after sign extension.
fn leb(src: &mut &[u8], signed: bool) -> u32 {
    let mut value = 0i64;
    for shift in (0..32).step_by(7) {
        let b = *src.split_off_first().unwrap();
        value |= i64::from(b & 127) << shift;
        if b & 128 == 0 {
            if !signed {
                return u32::try_from(value).unwrap();
            }
            if b & 64 != 0 {
                value |= -1i64 << (shift + 7);
            }
            return i32::try_from(value).unwrap() as u32;
        }
    }
    panic!("invalid Wasm32 integer")
}

fn chunk<'a>(src: &mut &'a [u8]) -> &'a [u8] {
    let len = leb(src, false) as usize;
    src.split_off(..len).unwrap()
}

struct Layout<'a> {
    pages: u32,
    fields: BTreeMap<&'a str, u32>,
    code: &'a [u8],
}

fn inspect<'a>(wasm: &'a [u8], entry: &str) -> Layout<'a> {
    let mut src = wasm.strip_prefix(b"\0asm\x01\0\0\0").unwrap();
    // The exact section list excludes imports, a start function and data.
    let [types, funcs, mut mem, mut globals, mut exports, mut body] =
        [1, 3, 5, 6, 7, 10].map(|id| {
            assert_eq!(src.split_off_first(), Some(&id));
            chunk(&mut src)
        });
    assert!(src.is_empty());
    assert_eq!(types, [1, 0x60, 1, 0x7f, 1, 0x7f]);
    assert_eq!(funcs, [1, 0]);
    mem = mem.strip_prefix(&[1, 1]).unwrap();
    let pages = leb(&mut mem, false);
    assert_eq!(leb(&mut mem, false), pages);
    assert!(mem.is_empty());

    let values: Vec<_> = (0..leb(&mut globals, false))
        .map(|_| {
            globals = globals.strip_prefix(&[0x7f, 0, 0x41]).unwrap();
            let value = leb(&mut globals, true);
            assert_eq!(globals.split_off_first(), Some(&0x0b));
            value
        })
        .collect();
    assert!(globals.is_empty());
    let mut fields = BTreeMap::new();
    let mut aliases = BTreeMap::new();
    for _ in 0..leb(&mut exports, false) {
        let key = std::str::from_utf8(chunk(&mut exports)).unwrap();
        let kind = *exports.split_off_first().unwrap();
        let index = leb(&mut exports, false);
        if kind == 3 {
            assert!(fields.insert(key, values[index as usize]).is_none());
        } else {
            assert!(aliases.insert(key, (kind, index)).is_none());
        }
    }
    assert!(exports.is_empty());
    assert_eq!(fields.len(), values.len());
    let name = format!("st_tensor_{entry}");
    assert_eq!(
        aliases,
        BTreeMap::from([("memory", (2, 0)), ("run", (0, 0)), (&*name, (0, 0))])
    );
    assert_eq!(leb(&mut body, false), 1);
    let code = chunk(&mut body);
    assert!(body.is_empty());
    assert_eq!(code.last(), Some(&0x0b));
    Layout {
        pages,
        fields,
        code,
    }
}

fn parameters(n: usize, shape: &str) -> String {
    (0..n)
        .map(|i| format!("x{i}:Tensor({shape})"))
        .collect::<Vec<_>>()
        .join(",")
}

fn emit(src: &str) -> Result<Vec<u8>, String> {
    method(src).function("main").unwrap().emit_wasm()
}

#[test]
fn last_byte_of_wasm32_is_usable_without_wrapping() {
    let huge = |n| parameters(n, "F64,4096,4096");
    let copy = |n| {
        emit(&format!(
            "def main({}):Tensor(F64,4096,4096)\nx0\nend",
            huge(n)
        ))
    };
    let full = copy(31).unwrap();
    let layout = inspect(&full, "main");
    assert_eq!(layout.pages, 65536);
    assert_eq!(layout.fields["input30_offset"], 30 << 27);
    assert_eq!(layout.fields["output_offset"], 31 << 27);
    assert_eq!(layout.fields["output_bytes"], 1 << 27);
    assert!(copy(32).unwrap_err().contains("Wasm32 address space"));

    // Place a scalar exactly in [2^32 - 8, 2^32). Adding one word must fail.
    let scalar = |n| {
        emit(&format!(
            "def main({},a:Tensor(F64,1,{n}),b:Tensor(F64,1,1)):Tensor(F64,1,1)\nb\nend",
            huge(31)
        ))
    };
    let last = scalar((1 << 24) - 2).unwrap();
    let layout = inspect(&last, "main");
    assert_eq!(layout.pages, 65536);
    assert_eq!(layout.fields["input_bytes"], 0xffff_fff8);
    assert_eq!(layout.fields["output_offset"], 0xffff_fff8);
    assert_eq!(layout.fields["output_bytes"], 8);
    // Memory offsets are unsigned LEBs. Returning the same address as
    // an i32.const uses the signed encoding of -8.
    for access in [
        [0x2b, 3, 0xf0, 0xff, 0xff, 0xff, 0x0f], // f64.load at 2^32 - 16
        [0x39, 3, 0xf8, 0xff, 0xff, 0xff, 0x0f], // f64.store at 2^32 - 8
    ] {
        assert!(layout.code.windows(access.len()).any(|w| w == access));
    }
    assert!(layout.code.ends_with(&[0x41, 0x78, 0x0b]));
    assert!(scalar((1 << 24) - 1)
        .unwrap_err()
        .contains("Wasm32 address space"));

    let scratch = |n| {
        emit(&format!(
            "def main({}):Tensor(F64,4096,4096)\nrelu(relu(x0))\nend",
            huge(n)
        ))
    };
    let with_scratch = scratch(30).unwrap();
    let layout = inspect(&with_scratch, "main");
    assert_eq!(layout.fields["input_bytes"], 30 << 27);
    assert_eq!(layout.fields["output_offset"], 31 << 27);
    assert!(scratch(31).unwrap_err().contains("Wasm32 address space"));
}

fn relu(kind: &str, n: usize) -> String {
    let ty = format!("Tensor({kind},1,{n})");
    format!("def main(x:{ty}):{ty}\nrelu(x)\nend")
}

#[test]
fn memory_rounds_up_only_after_the_last_complete_page() {
    for (kind, n) in [("F32", 8192), ("F64", 4096)] {
        for (cols, pages) in [(n - 1, 1), (n, 1), (n + 1, 2)] {
            let image = emit(&relu(kind, cols)).unwrap();
            let layout = inspect(&image, "main");
            assert_eq!(layout.pages, pages);
            assert_eq!(layout.fields["output_offset"], layout.fields["input_bytes"]);
            assert_eq!(layout.fields["output_bytes"], layout.fields["input_bytes"]);
        }
    }
}

fn chain(n: usize) -> String {
    let mut src = String::from("def main(x0:Tensor(F64,1,1)):Tensor(F64,1,1)\n");
    for i in 0..n {
        writeln!(src, "x{} = add(x{i},x0)", i + 1).unwrap();
    }
    writeln!(src, "x{n}\nend").unwrap();
    src
}

fn many_inputs(n: usize) -> String {
    format!(
        "def main({}):Tensor(F32,1,1)\nx4095\nend",
        parameters(n, "F32,1,1")
    )
}

#[test]
fn declared_inputs_and_live_stages_have_separate_inclusive_limits() {
    let image = emit(&many_inputs(4096)).unwrap();
    let layout = inspect(&image, "main");
    assert_eq!(layout.fields["input_count"], 4096);
    assert_eq!(layout.fields["input4095_offset"], 4095 * 4);
    assert_eq!(layout.fields["output_offset"], 4096 * 4);
    assert!(emit(&many_inputs(4097))
        .unwrap_err()
        .contains("4096 inputs"));

    let m = method(&chain(4096));
    let f = m.function("main").unwrap();
    assert_eq!(f.kernel_count(), 4096);
    assert_eq!(f.workspace_len(), 4095);
    let image = f.emit_wasm().unwrap();
    let layout = inspect(&image, "main");
    assert_eq!(layout.fields["input_count"], 1);
    assert_eq!(layout.fields["output_offset"], 4096 * 8);
    assert!(emit(&chain(4097)).unwrap_err().contains("4096 stages"));
}

fn graph(kind: &str) -> String {
    format!("def layer(a:Tensor({kind},2,3),w:Tensor({kind},3,7),b:Tensor({kind},7,1),c:Tensor({kind},2,1),s:Tensor({kind},1,1)):Tensor({kind},2,7)
  product = matmul(a,w)
  bias = transpose(b)
  values = relu(add(product,bias))
  z = sub(mul(values,s),c)
  add(sum_rows(z),sum_cols(z))
end")
}

#[test]
fn only_the_selected_method_and_its_live_buffers_are_published() {
    let copy = "def copy(x:Tensor(F64,2,4)):Tensor(F64,2,4)\nunused = relu(x)\nx\nend";
    for (kind, width) in [("F32", 4), ("F64", 8)] {
        let src = graph(kind);
        let module = parse(&[("a.sator", copy), ("b.sator", &src)]).unwrap();
        assert!(module.function("missing").is_err());
        let f = module.function("layer").unwrap();
        let image = f.emit_wasm().unwrap();
        assert_eq!(
            image,
            method(&src).function("layer").unwrap().emit_wasm().unwrap()
        );
        let layout = inspect(&image, "layer");
        assert_eq!(layout.pages, 1);
        assert_eq!(layout.fields["input_count"], 5);
        assert_eq!(layout.fields["element_bytes"], width);
        for (i, offset) in [0, 6, 27, 34, 36].into_iter().enumerate() {
            assert_eq!(layout.fields[&*format!("input{i}_offset")], width * offset);
        }
        assert_eq!(layout.fields["input_bytes"], width * 37);
        assert_eq!(f.kernel_count(), 7);
        assert_eq!(f.workspace_len(), 58);
        assert_eq!(layout.fields["output_offset"], width * (37 + 58));
        assert_eq!(layout.fields["output_bytes"], width * 14);
        assert_eq!(layout.fields["output_rows"], 2);
        assert_eq!(layout.fields["output_cols"], 7);

        let id = module.function("copy").unwrap().emit_wasm().unwrap();
        let fields = inspect(&id, "copy").fields;
        assert_eq!(fields["input_bytes"], 64);
        assert_eq!(fields["output_offset"], 64);
        assert_eq!(fields["output_bytes"], 64);
    }
}

#[test]
fn matrix_products_emit_loops_of_bounded_size() {
    for kind in ["F32", "F64"] {
        let size = |n| {
            let ty = format!("Tensor({kind},{n},{n})");
            let src = format!("def main(a:{ty},b:{ty}):{ty}\nmatmul(a,b)\nend");
            inspect(&emit(&src).unwrap(), "main").code.len()
        };
        // Match the encoded widths of the loop bounds and byte offsets.
        assert_eq!(size(768), size(2048));
        // Crossing a LEB width boundary can change the byte count slightly.
        assert!(size(4096) < 1024);
    }
}

#[test]
fn export_name_budget_includes_the_prefix() {
    let name = "x".repeat(100_000 - "st_tensor_".len());
    let build = |name: &str| {
        let src = format!("def {name}(x:Tensor(F32,1,1)):Tensor(F32,1,1)\nx\nend");
        method(&src).function(name).unwrap().emit_wasm()
    };
    inspect(&build(&name).unwrap(), &name);
    assert!(build(&format!("{name}x"))
        .unwrap_err()
        .contains("Wasm name limit"));
}

fn check_node(f: &Function, input: &[u8], expected: &[u8]) {
    let dir = support::Scratch::new("tensor-wasm");
    let shapes: Vec<_> = f.inputs().iter().map(|(_, s)| [s.rows, s.cols]).collect();
    let out = f.output();
    let layout = format!(
        r#"{{"element_bytes":{},"inputs":{shapes:?},"output":[{},{}],"scratch_words":{}}}"#,
        out.element.bytes(),
        out.rows,
        out.cols,
        f.workspace_len()
    );
    dir.file("layout.json", &layout);
    fs::write(dir.0.join("module.wasm"), f.emit_wasm().unwrap()).unwrap();
    fs::write(dir.0.join("input.bin"), input).unwrap();
    let result = Command::new("node")
        .arg(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tools/check_tensor_wasm.mjs"
        ))
        .args(["module.wasm", f.name(), "layout.json"])
        .current_dir(&dir.0)
        .stdin(fs::File::open(dir.0.join("input.bin")).unwrap())
        .output()
        .expect("node must be on PATH");
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, expected, "{}", f.name());
}

#[test]
#[ignore = "requires Node"]
fn raw_execution_checks_words_shapes_and_repeated_calls() {
    for kind in ["F32", "F64"] {
        let floats = |xs: &[f64]| -> Vec<u8> {
            if kind == "F32" {
                xs.iter().flat_map(|&x| (x as f32).to_le_bytes()).collect()
            } else {
                xs.iter().flat_map(|x| x.to_le_bytes()).collect()
            }
        };
        let module = method(&graph(kind));
        // Independently calculated row totals are 53 and 101. Broadcast
        // these against the seven column sums of the shared intermediate.
        let data = [
            1., 2., -1., -2., 1., 3., // a
            1., -2., 3., 4., 0., 1., -1., // w row 0
            2., 0., -1., 1., 2., 3., 1., // w row 1
            3., 4., 5., -2., 1., 0., 2., // w row 2
            1., -2., 3., 4., 5., -6., 7., // b
            1., 3., // c
            2., // s
        ];
        let expected = [
            75., 77., 71., 73., 85., 51., 93., 123., 125., 119., 121., 133., 99., 141.,
        ];
        check_node(
            module.function("layer").unwrap(),
            &floats(&data),
            &floats(&expected),
        );

        // A direct return must publish the canonical quiet NaN while
        // preserving the signs of zeros, subnormals and infinities.
        let m = method(&format!(
            "def copy(x:Tensor({kind},2,4)):Tensor({kind},2,4)\nx\nend"
        ));
        let f = m.function("copy").unwrap();
        let activation = method(&relu(kind, 8));
        let act = activation.function("main").unwrap();
        if kind == "F32" {
            let words = |xs: [u32; 8]| {
                xs.into_iter()
                    .flat_map(u32::to_le_bytes)
                    .collect::<Vec<_>>()
            };
            let mut bits = [
                0,
                1 << 31,
                1,
                (1 << 31) + 1,
                0x7f800000,
                0xff800000,
                0xff800001,
                0x7fc01234,
            ];
            let raw = words(bits);
            bits[6..].fill(0x7fc00000);
            check_node(f, &raw, &words(bits));
            bits[1] = 0;
            bits[3] = 0;
            bits[5] = 0;
            check_node(act, &raw, &words(bits));
        } else {
            let words = |xs: [u64; 8]| {
                xs.into_iter()
                    .flat_map(u64::to_le_bytes)
                    .collect::<Vec<_>>()
            };
            let mut bits = [
                0,
                1 << 63,
                1,
                (1 << 63) + 1,
                0x7ff0000000000000,
                0xfff0000000000000,
                0xfff0000000000001,
                0x7ff8123456789abc,
            ];
            let raw = words(bits);
            bits[6..].fill(0x7ff8000000000000);
            check_node(f, &raw, &words(bits));
            bits[1] = 0;
            bits[3] = 0;
            bits[5] = 0;
            check_node(act, &raw, &words(bits));
        }

        // Put distinct values on opposite sides of the first page boundary.
        let n = if kind == "F32" { 8193 } else { 4097 };
        let m = method(&relu(kind, n));
        let mut data = vec![-3.; n];
        data[0] = -0.;
        data[n - 3] = 11.;
        data[n - 2] = 42.;
        let mut expected = vec![0.; n];
        expected[n - 3] = 11.;
        expected[n - 2] = 42.;
        check_node(
            m.function("main").unwrap(),
            &floats(&data),
            &floats(&expected),
        );

        // First row distinguishes reassociation and bias added too early.
        // In row two only a contracted multiply-add would leave -epsilon².
        let (large, eps) = if kind == "F32" {
            (2f64.powi(24), f64::from(f32::EPSILON))
        } else {
            (2f64.powi(53), f64::EPSILON)
        };
        for n in [1, 4, 5, 6, 7, 11] {
            let src = format!("def ordered(a:Tensor({kind},2,3),w:Tensor({kind},3,{n}),b:Tensor({kind},2,1)):Tensor({kind},2,{n})
  add(matmul(a,w),b)
end");
            let m = method(&src);
            let mut data = vec![large, 1., -large, -1., 1. + eps, 0.];
            for v in [1., 1. - eps, 1.] {
                data.extend(std::iter::repeat_n(v, n));
            }
            data.extend([3., 0.]);
            let mut expected = vec![3.; n];
            expected.resize(2 * n, 0.);
            check_node(
                m.function("ordered").unwrap(),
                &floats(&data),
                &floats(&expected),
            );
        }
    }
    let m = method(&many_inputs(4096));
    let mut raw = vec![0u8; 4096 * 4];
    raw[4095 * 4..].copy_from_slice(&42f32.to_le_bytes());
    check_node(m.function("main").unwrap(), &raw, &42f32.to_le_bytes());
    let m = method(&chain(4096));
    check_node(
        m.function("main").unwrap(),
        &1f64.to_le_bytes(),
        &4097f64.to_le_bytes(),
    );
}
