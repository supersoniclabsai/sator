use super::*;

fn dense(m: usize, k: usize, n: usize) -> Function {
    let source = format!(
        "def layer(x:Tensor(F32,{m},{k}), w:Tensor(F32,{k},{n}), b:Tensor(F32,1,{n})) : Tensor(F32,{m},{n})\n\
         product = matmul(x,w)\n\
         relu(add(product,b))\nend"
    );
    parse(&[("layer.sator", &source)])
        .unwrap()
        .functions
        .remove(0)
}

fn values(n: usize, seed: u32) -> Vec<f32> {
    let mut state = seed;
    (0..n)
        .map(|_| {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            (state as i32 as f32) * 1e-9
        })
        .collect()
}

fn reference(x: &[f32], w: &[f32], b: &[f32], k: usize) -> Vec<f32> {
    let mut result = Vec::new();
    for row in x.chunks_exact(k) {
        for j in 0..b.len() {
            let mut sum = 0.0;
            for t in 0..k {
                sum += row[t] * w[t * b.len() + j];
            }
            sum += b[j];
            result.push(if sum <= 0.0 { 0.0 } else { sum });
        }
    }
    result
}

fn bits(xs: &[f32]) -> Vec<u32> {
    xs.iter().map(|v| v.to_bits()).collect()
}

#[test]
fn checked_shapes_reject_bad_inputs() {
    assert!(Shape::new(usize::MAX, 2).is_err());
    assert!(Shape::new(1, MAX_ELEMENTS + 1).is_err());
    for (source, reason) in [
        (
            "def f(a:Tensor(F32,0,1)):Tensor(F32,1,1)\na\nend",
            "positive",
        ),
        ("def f(a:Tensor(F32,x,1)):Tensor(F32,1,1)\na\nend", "static"),
        (
            "def f(a:Tensor(F32,1,2)):Tensor(F32,1,2)\nmatmul(a,a)\nend",
            "inner dimensions",
        ),
        (
            "def f(a:Tensor(F32,2,1)):Tensor(F32,1,2)\na\nend",
            "declared",
        ),
        (
            "def f(a:Tensor(F32,2,1)):Tensor(F32,2,1)\na = a\na\nend",
            "duplicate",
        ),
        (
            "def f(a:Tensor(F32,2,1)):Tensor(F32,2,1)\ny\nend",
            "unknown tensor binding",
        ),
        (
            "def f(a:Tensor(F32,2,1)):Tensor(F32,2,1)\nfoo(a)\nend",
            "unknown tensor operation",
        ),
        (
            "def f(a:Tensor(F32,2,1), b:Tensor(F32,3,1)):Tensor(F32,2,1)\nsub(a,b)\nend",
            "broadcast",
        ),
        (
            "def f(a:Tensor(F32,8192,1)):Tensor(F32,1,1)\nmatmul(a,transpose(a))\nend",
            "exceeds",
        ),
        (
            "def f(a:Tensor(F32,2,1)):Tensor(F32,2,1)\nrelu(a,a)\nend",
            "expected ')'",
        ),
        (
            "def f(a:Tensor(F32,2,1)):Tensor(F32,2,1)\na\nend forged",
            "line break",
        ),
    ] {
        let err = parse(&[("bad.sator", source)]).unwrap_err();
        assert!(
            err.starts_with("bad.sator:") && err.contains(reason),
            "{err}"
        );
    }
    let f = dense(3, 4, 5);
    assert!(f.run(&[]).is_err());
    assert!(f.run(&[&[0.0; 12], &[0.0; 20], &[0.0; 6]]).is_err());
    assert!(f
        .run_into(
            &[&[0.0; 12], &[0.0; 20], &[0.0; 5]],
            &mut [0.0; 12],
            &mut []
        )
        .is_err());
}

#[test]
fn odd_tiles_and_worker_boundaries_match_independent_scalar_order() {
    for (m, k, n) in [
        (1, 1, 1),
        (3, 15, 32),
        (4, 16, 31),
        (9, 17, 33),
        (16, 32, 16),
        (19, 63, 17),
        (127, 129, 137),
    ] {
        let layer = dense(m, k, n);
        assert_eq!(layer.kernel_count(), 1);
        assert_eq!(layer.workspace_len(), 0);
        let x = values(m * k, 10);
        let w = values(k * n, 11);
        let b = values(n, 12);
        let expected = reference(&x, &w, &b, k);
        let out = layer.run(&[&x, &w, &b]).unwrap();
        assert_eq!(bits(&out), bits(&expected));
    }
}

#[test]
fn bias_is_applied_after_reduction_and_relu_preserves_nan() {
    let f = dense(1, 2, 3);
    let x = [1.0, 1.0];
    let w = [1e30, -1.0, f32::NAN, -1e30, -1.0, 0.0];
    let output = f.run(&[&x, &w, &[1.0, 0.0, 0.0]]).unwrap();
    assert_eq!(output[0], 1.0);
    assert_eq!(output[1].to_bits(), 0);
    assert!(output[2].is_nan());
}

#[test]
fn exact_shape_for_private_fusion_with_a_late_bias() {
    let source = "def f(a:Tensor(F32,1,2), b:Tensor(F32,2,3), c:Tensor(F32,3,1)):Tensor(F32,1,3)
        product = matmul(a,b)
        bias = transpose(c)
        relu(add(product,bias))
        end";
    let m = parse(&[("f.sator", source)]).unwrap();
    let f = m.function("f").unwrap();
    assert_eq!(f.kernel_count(), 2);
    assert_eq!(f.workspace_len(), 3);
    assert_eq!(
        f.run(&[&[1., 2.], &[1., 2., 3., 4., 5., 6.], &[-10., 0., 10.]])
            .unwrap(),
        [0., 12., 25.]
    );
    let broad = "def f(a:Tensor(F32,1,1), b:Tensor(F32,3,1)):Tensor(F32,3,1)
        relu(add(matmul(a,a), b))
        end";
    let m = parse(&[("f.sator", broad)]).unwrap();
    let f = m.function("f").unwrap();
    assert_eq!(f.kernel_count(), 3);
    assert_eq!(f.run(&[&[2.], &[-5., 1., 3.]]).unwrap(), [0., 5., 7.]);
}

#[test]
fn shared_product_stays_live_and_workspace_is_reusable() {
    let source = "def shared(a:Tensor(F32,2,2)):Tensor(F32,2,2)
        p = matmul(a,a)
        diff = sub(relu(add(p,a)),p)
        diff
        end";
    let m = parse(&[("shared.sator", source)]).unwrap();
    let f = m.function("shared").unwrap();
    assert_eq!(f.kernel_count(), 4);
    assert_eq!(f.workspace_len(), 12);
    let mut out = [0.0; 4];
    let x = [1., 2., 3., 4.];
    assert!(f.run_into(&[&x], &mut out, &mut [0.0; 11]).is_err());
    let mut scratch = [f32::NAN; 13];
    for _ in 0..3 {
        f.run_into(&[&x], &mut out, &mut scratch).unwrap();
        assert_eq!(out, x);
        assert!(scratch[12].is_nan());
    }
}

#[test]
fn broadcast_transpose_and_ordered_reductions() {
    let source = "def f(a:Tensor(F32,2,1), b:Tensor(F32,1,3)):Tensor(F32,1,1)
          mass = mul(a,b)
          sum_cols(sum_rows(transpose(mass)))
        end
        def id(x:Tensor(F32,1,1)):Tensor(F32,1,1)
          x
        end";
    let m = parse(&[("mixed.sator", source)]).unwrap();
    assert_eq!(m.functions().len(), 2);
    let f = m.function("f").unwrap();
    assert_eq!(f.run(&[&[1., 3.], &[1., 2., 5.]]).unwrap(), [32.]);
    assert_eq!(m.function("id").unwrap().run(&[&[99.]]).unwrap(), [99.]);
    assert!(parse(&[("a.sator", source), ("b.sator", source)]).is_err());
}

#[test]
fn cuda_covers_full_and_partial_tiles_and_emits_only_one_fused_launch() {
    let f = dense(17, 19, 33);
    let src = f.emit_cuda().unwrap();
    assert_eq!(src.matches("<<<").count(), 1);
    assert!(src.contains("<<<6u, dim3(16, 16)"));
    assert_eq!(src.matches("__syncthreads();").count(), 2);
    assert!(src.contains("if (base + t < 19u)"));
    assert!(src.contains("if (row < 17u && col < 33u)"));
    assert!(src.contains("__fadd_rn(v, __fmul_rn("));
    assert!(src.contains("v = __fadd_rn(v, bias["));
    assert!(!src.contains("cudaMalloc"));
    let c = f.emit_c().unwrap();
    assert!(c.contains("st_tensor_layer"));
    assert!(c.contains("st_overlap("));
}

#[cfg(target_os = "linux")]
mod native;

mod exact;
