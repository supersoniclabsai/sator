// Generated from opera/comparison.sator by cargo run --example bootstrap -- --write.

pub(super) fn decide_lt(v0: u32, v1: u32, v2: u32, v3: u32) -> u32 {
    let v4 = v1 < v2;
    let v5 = 1u32;
    let v6 = v3 <= v0;
    let v7 = 0u32;
    let v8 = 2u32;
    let v9 = if v6 { v7 } else { v8 };
    if v4 {
        v5
    } else {
        v9
    }
}

pub(super) fn disjoint(v0: u32, v1: u32, v2: u32, v3: u32) -> bool {
    let v4 = v0 & v3;
    let v5 = v0 != v4;
    let v6 = v1 & v2;
    let v7 = v2 != v6;
    v5 | v7
}
