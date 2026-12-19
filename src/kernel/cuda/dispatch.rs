//! One launch wrapper per worker. Each active lane owns two words for
//! each wide field and one for each other scalar. Failures share one atomic status.
//! Reassemble tuples only after all lanes have reported success.

use super::{array, fields, parameter, plan::Storage, ty, value_type, Module, Result, Ty};
use std::fmt::Write;

fn stores(out: &mut String, ty: &Ty, path: &str, index: &mut usize) {
    if let Ty::Tuple(ts) = ty {
        for (k, t) in ts.iter().enumerate() {
            stores(out, t, &format!("{path}.f{k}"), index);
        }
    } else if matches!(ty, Ty::U64 | Ty::I64) {
        for shift in [0, 32] {
            let _ = writeln!(
                out,
                "    words[{}ull * n + i] = static_cast<StWord>({path} >> {shift});",
                *index
            );
            *index += 1;
        }
    } else if ty == &Ty::F64 {
        for part in ["lo", "hi"] {
            let _ = writeln!(
                out,
                "    words[{}ull * n + i] = st_bits_{part}({path});",
                *index
            );
            *index += 1;
        }
    } else {
        let value = if ty == &Ty::F32 {
            format!("st_bits({path})")
        } else {
            path.to_owned()
        };
        let _ = writeln!(out, "    words[{}ull * n + i] = {value};", *index);
        *index += 1;
    }
}

fn load(ty: &Ty, index: &mut usize) -> Result<String> {
    if let Ty::Tuple(ts) = ty {
        let args = ts
            .iter()
            .map(|t| load(t, index))
            .collect::<Result<Vec<_>>>()?;
        Ok(format!("{}{{{}}}", value_type(ty)?, args.join(", ")))
    } else if matches!(ty, Ty::U64 | Ty::I64) {
        let lo = *index;
        *index += 2;
        Ok(format!(
            "(uint64_t(data[{lo}ull * n + i]) | (uint64_t(data[{}ull * n + i]) << 32))",
            lo + 1
        ))
    } else if ty == &Ty::F64 {
        let lo = *index;
        *index += 2;
        Ok(format!(
            "st_as_double(data[{lo}ull * n + i], data[{}ull * n + i])",
            lo + 1
        ))
    } else {
        let input = format!("data[{}ull * n + i]", *index);
        *index += 1;
        if ty == &Ty::F32 {
            Ok(format!("st_as_float({input})"))
        } else {
            Ok(input)
        }
    }
}

pub(super) fn emit(out: &mut String, module: &Module, id: usize, storage: &Storage) -> Result<()> {
    let f = &module.functions[id];
    let ret = ty(&f.ret, false)?;
    let width = match storage.row {
        Some(size) => size,
        None => fields(&f.ret)?,
    };
    let mut device = vec![
        String::from("StWord n"),
        "StWord* words".into(),
        "StWord* flags".into(),
    ];
    let mut host = vec![String::from("StWord n")];
    let mut params = vec![String::from("bool Keep = false")];
    let mut args = vec![String::from("failure"), "i".into()];
    let mut launcher = vec![String::from("n"), "words.p".into(), "flags.p".into()];
    let mut uploads = String::new();
    for (j, (_, t)) in f.params.iter().enumerate().skip(1) {
        device.push(format!("{} p{j}", parameter(t, true)?));
        args.push(format!("p{j}"));
        if let Some(item) = array(t) {
            params.push(format!("class T{j}"));
            host.push(format!("const T{j}& p{j}"));
            if array(item).is_some() {
                let _ = writeln!(uploads, "    StTable input{j}(p{j});");
                launcher.push(format!("input{j}.view"));
                continue;
            }
            let ty = value_type(item)?;
            let _ = writeln!(uploads, "    StInput<{ty}> input{j}(p{j});");
            launcher.push(format!("input{j}.view"));
        } else {
            host.push(format!("{} p{j}", parameter(t, false)?));
            launcher.push(format!("p{j}"));
        }
    }
    if storage.words > 0 {
        let _=writeln!(uploads,"    if ({}ull * n > 268435456ull) throw std::runtime_error(\"CUDA workspace exceeds 1 GiB\");",storage.words);
    }
    for (j, (element, len)) in storage.external.iter().enumerate() {
        let t = value_type(element)?;
        device.push(format!("{t}* pool{j}"));
        args.push(format!("pool{j} + {len}ull * i"));
        let _ = writeln!(uploads, "    StStorage<{t}> pool{j}({len}ull * n);");
        launcher.push(format!("pool{j}.p"));
    }
    let _ = writeln!(
        out,
        "static __global__ void st_kernel{id}({}) {{",
        device.join(", ")
    );
    out.push_str(
        "    const uint64_t position = static_cast<uint64_t>(blockIdx.x) * blockDim.x + threadIdx.x;\n\
         \x20   if (position >= n) return;\n\
         \x20   const StWord i = static_cast<StWord>(position);\n\
         \x20   StWord failure = 0u;\n"
    );
    if storage.row.is_some() {
        let _ = writeln!(out, "    st_d{id}({}, words, n, i);", args.join(", "));
    } else {
        let _ = writeln!(
            out,
            "    const auto answer = st_d{id}({});",
            args.join(", ")
        );
    }
    out.push_str("    if (failure) { atomicMax(flags, failure); return; }\n");
    if storage.row.is_none() {
        stores(out, &f.ret, "answer", &mut 0);
    }
    out.push_str("}\n");
    let _ = writeln!(
        out,
        "template<{}> static auto st_launch{id}({}) {{",
        params.join(", "),
        host.join(", ")
    );
    let _ = writeln!(out, "    if (!n) {{\n        if constexpr (Keep) return StHeld{{StStorage<StWord>(0), 0u, {width}u}};\n        else return std::vector<{ret}>{{}};\n    }}\n    st_grid(n);");
    let _ = writeln!(
        out,
        "    StStorage<StWord> words({width}ull * n), flags(1);\n    st_check(cudaMemset(flags.p, 0, sizeof(StWord)));"
    );
    out.push_str(&uploads);
    let _ = writeln!(
        out,
        "    st_kernel{id}<<<static_cast<unsigned>((n + 127ull) / 128ull), 128>>>({});",
        launcher.join(", ")
    );
    out.push_str("    st_finish(flags);\n");
    decode(out, &f.ret, storage, width)
}

/// Both dispatchers use the same checked result planes. A kept result
/// moves into a single owner, otherwise rebuild the host's element type.
pub(super) fn decode(out: &mut String, result: &Ty, storage: &Storage, width: usize) -> Result<()> {
    let ret = ty(result, false)?;
    let _ = writeln!(
        out,
        "    if constexpr (Keep) return StHeld{{std::move(words), n, {width}u}};\n    else {{"
    );
    if let Some(length) = storage.row {
        let _=writeln!(out,"    auto data = words.download();\n    std::vector<{ret}> answer(n, std::vector<StWord>({length}));");
        let _=writeln!(out,"    for (size_t i=0; i<n; ++i) for (size_t j=0; j < {length}u; ++j) answer[i][j] = data[j*n+i];");
        out.push_str("    return answer;\n");
    } else if matches!(result, Ty::U32 | Ty::I32 | Ty::Bool) {
        out.push_str("    return words.download();\n");
    } else {
        let _ = writeln!(
            out,
            "    auto data = words.download();\n    std::vector<{ret}> answer(n);"
        );
        let _ = writeln!(
            out,
            "    for (StWord i=0u; i<n; ++i) answer[i] = {};",
            load(result, &mut 0)?
        );
        out.push_str("    return answer;\n");
    }
    out.push_str("    }\n}\n");
    Ok(())
}
