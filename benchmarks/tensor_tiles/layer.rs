// Standalone Rust compute function. The harness supplies the exact
// input parser, validation, allocation and output writer used by SATOR.
const D: usize = 256;

fn finish(z: f32) -> f32 {
    if z.is_nan() {
        f32::from_bits(0x7fc00000)
    } else if z <= 0.0 {
        0.0
    } else {
        z
    }
}

fn rows(x: &[[f32; D]], w: &[[f32; D]], bias: &[f32; D], dst: &mut [[f32; D]]) {
    for (input, out) in x.iter().zip(dst) {
        let mut sums = [0f32; D];
        for (&value, weight) in input.iter().zip(w) {
            for j in 0..D {
                sums[j] += value * weight[j];
            }
        }
        for j in 0..D {
            out[j] = finish(sums[j] + bias[j]);
        }
    }
}

fn layer(inputs: &[&[f32]], output: &mut [f32], threads: usize) {
    let x = inputs[0].as_chunks::<D>().0;
    let w = inputs[1].as_chunks::<D>().0;
    let bias: &[f32; D] = inputs[2].try_into().unwrap();
    let dst = output.as_chunks_mut::<D>().0;
    let team = if threads == 1 {
        1
    } else {
        std::thread::available_parallelism().map_or(1, |n| n.get().min(threads).min(16))
    };
    if team == 1 {
        rows(x, w, bias, dst);
        return;
    }
    let block = D.div_ceil(team).div_ceil(4) * 4;
    let (caller, rest) = dst.split_at_mut(block);
    std::thread::scope(|scope| {
        for (part, tail) in rest.chunks_mut(block).zip(x[block..].chunks(block)) {
            scope.spawn(move || rows(tail, w, bias, part));
        }
        rows(&x[..block], w, bias, caller);
    });
}
