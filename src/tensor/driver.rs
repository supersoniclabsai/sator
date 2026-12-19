//! C11 wrapper for one trusted, preassembled tensor method.
//! See proof/TensorDriver.lean for the transfer and publication contracts.
use super::{Function, Result};
use std::fmt::Write;

const MAX_IMAGE: usize = 32 * 1024 * 1024;

fn validate_image(bytes: &[u8]) -> Result<()> {
    if bytes.len() > MAX_IMAGE {
        return Err("embedded CUDA image exceeds 32 MiB".into());
    }
    let bad = "expected a native CUDA ELF image for sm_70 or newer";
    if bytes.len() < 64
        || !bytes.starts_with(b"\x7fELF\x02\x01\x01")
        || bytes[16..20] != [2, 0, 190, 0]
    {
        return Err(bad.into());
    }
    let arch = match (bytes[7], bytes[8]) {
        (51, 7) => bytes[48],
        (65, 8) => bytes[49],
        _ => return Err(bad.into()),
    };
    if arch < 70 {
        return Err(bad.into());
    }
    Ok(())
}

impl Function {
    /// Generate a synchronous, host-pointer C11 library with the same
    /// seven arguments as [Self::emit_c]. Requires the CUDA Driver API.
    ///
    /// Only pass the trusted native assembler output for this method's
    /// [Self::emit_ptx] at the intended architecture. ELF checks cannot
    /// authenticate code or establish the link to a particular source.
    pub fn emit_driver(&self, cubin: &[u8]) -> Result<String> {
        validate_image(cubin)?;
        let launches = self.ptx_launches()?;
        if self.name.starts_with('_')
            || self.name.contains("__")
            || self.name.len() + "st_tensor_".len() > 31
        {
            return Err(
                "tensor export requires a non-reserved name of at most 21 characters".into(),
            );
        }

        // The checked layout has at most 512 argument pointers, with
        // 2^24 elements per input/result and at most 2^26 elements of scratch.
        let output = self.output().len();
        let inputs: Vec<u64> = self.inputs.iter().map(|(_, s)| s.len() as u64).collect();
        let scratch = (self.workspace > 0).then_some(self.workspace as u64);
        let width = self.output().element.bytes() as u64;
        let pin = inputs.iter().sum::<u64>().max(output as u64) * width;
        // Each upload and the entire output must fit in a single staging span.
        let pin = pin.min(super::MAX_ELEMENTS as u64 * width);
        let mut arena = 0u64;
        let offsets: Vec<_> = inputs
            .iter()
            .copied()
            .chain([output as u64])
            .chain(scratch)
            .map(|words| {
                let offset = arena;
                arena += (words * width).next_multiple_of(128);
                offset
            })
            .collect();
        let mut text = String::from(PRELUDE);
        text.push_str(self.output().element.c_type());
        let _ = writeln!(text, "#define ST_ENTRY st_tensor_{}", self.name);
        let _ = writeln!(
            text,
            "enum {{ ST_INPUTS = {}, ST_ARGS = {}, ST_RESULT = {output}, ST_WORK = {} }};",
            inputs.len(),
            offsets.len(),
            self.workspace
        );
        let _ = writeln!(text, "static const size_t st_device_bytes = {arena}ull;");
        let _ = writeln!(text, "static const size_t st_pinned_bytes = {pin}ull;");
        numbers(&mut text, "st_words", &inputs);
        numbers(&mut text, "st_offsets", &offsets);
        text.push_str("static const struct st_stage st_stages[] = {\n");
        for launch in launches {
            let [gx, gy, gz] = launch.grid;
            let [bx, by, bz] = launch.block;
            let _ = writeln!(
                text,
                "    {{\"{}\", {gx}u, {gy}u, {gz}u, {bx}u, {by}u, {bz}u}},",
                launch.name
            );
        }
        text.push_str("};\n_Alignas(16) static const unsigned char st_image[] = {\n");
        text.reserve(cubin.len() * 5);
        for row in cubin.chunks(32) {
            for &b in row {
                let _ = write!(text, "{b},");
            }
            text.push('\n');
        }
        text.push_str("};\n");
        text.push_str(WRAPPER);
        Ok(text)
    }
}

fn numbers(text: &mut String, name: &str, values: &[u64]) {
    let _ = writeln!(text, "static const size_t {name}[] = {{");
    for row in values.chunks(8) {
        for v in row {
            let _ = write!(text, " {v}ull,");
        }
        text.push('\n');
    }
    text.push_str("};\n");
}

const PRELUDE: &str = r#"/* Sator tensor library. C11, CUDA Driver API. */
#include <cuda.h>
#include <float.h>
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(CHAR_BIT == 8, "8-bit byte required");
_Static_assert(sizeof(void *) == 8 && sizeof(uintptr_t) == 8 && sizeof(size_t) == 8 &&
               sizeof(CUdeviceptr) == 8, "64-bit host and device required");

struct st_stage {
    const char *name;
    unsigned int gx, gy, gz, bx, by, bz;
};

"#;

const WRAPPER: &str = r#"
static int st_valid(const void *p, size_t n, size_t width, size_t alignment) {
    uintptr_t a = (uintptr_t)p;
    return p != NULL && a % alignment == 0 && n <= (UINTPTR_MAX - a) / width;
}

static int st_overlap(const void *p, size_t pn, const void *q, size_t qn) {
    uintptr_t a = (uintptr_t)p, b = (uintptr_t)q;
    return a <= b ? b - a < pn : a - b < qn;
}

static int st_validate(const st_real *const *inputs, const size_t *lengths, size_t count,
                       st_real *output, size_t output_count, st_real *scratch, size_t scratch_count,
                       size_t work) {
    const uint32_t one = 1;
    if (*(const unsigned char *)&one != 1 || count != ST_INPUTS || output_count != ST_RESULT ||
        !st_valid(inputs, count, sizeof(*inputs), _Alignof(const st_real *)) ||
        !st_valid(lengths, count, sizeof(*lengths), _Alignof(size_t)) ||
        !st_valid(output, output_count, sizeof(st_real), sizeof(st_real))) return -1;
    size_t out = output_count * sizeof(st_real), temp = work * sizeof(st_real);
    if (st_overlap(output, out, inputs, count * sizeof(*inputs)) ||
        st_overlap(output, out, lengths, count * sizeof(*lengths))) return -2;
    if (work) {
        if (scratch_count < work || !st_valid(scratch, work, sizeof(st_real), sizeof(st_real))) return -1;
        if (st_overlap(scratch, temp, output, out) ||
            st_overlap(scratch, temp, inputs, count * sizeof(*inputs)) ||
            st_overlap(scratch, temp, lengths, count * sizeof(*lengths))) return -2;
    }
    for (size_t i = 0; i < count; ++i) {
        if (lengths[i] != st_words[i] ||
            !st_valid(inputs[i], lengths[i], sizeof(st_real), sizeof(st_real))) return -1;
        size_t bytes = lengths[i] * sizeof(st_real);
        if (st_overlap(inputs[i], bytes, output, out) ||
            (work && st_overlap(inputs[i], bytes, scratch, temp))) return -2;
    }
    return 0;
}

enum st_resource { ST_NONE, ST_PRIMARY, ST_PUSHED, ST_STREAM, ST_LOADED, ST_PINNED, ST_ARENA };

static void st_record(int *status, CUresult result) {
    if (!*status && result != CUDA_SUCCESS) *status = (int)result;
}

#define ST_CHECK(expr) do { \
    CUresult st_status = (expr); \
    if (st_status != CUDA_SUCCESS) { status = (int)st_status; goto cleanup; } \
} while (0)

/* Counts are st_real elements, including scratch. All arguments are host pointers.
   On success return 0. Failures leave the output unchanged.
   -1 invalid buffer, -2 overlap, -3 host allocation, positive CUDA driver error. */
#if defined(_WIN32)
__declspec(dllexport)
#elif defined(__GNUC__)
__attribute__((visibility("default")))
#endif
int ST_ENTRY(const st_real *const *inputs, const size_t *lengths, size_t count,
             st_real *output, size_t output_count, st_real *scratch, size_t scratch_count) {
    int status = st_validate(inputs, lengths, count, output, output_count, scratch, scratch_count, ST_WORK);
    if (status) return status;
    const size_t out_bytes = output_count * sizeof(st_real);
    void *candidate = malloc(out_bytes);
    if (!candidate) return -3;

    CUdevice device = 0;
    CUcontext context = NULL, popped = NULL;
    CUstream stream = NULL;
    CUmodule module = NULL;
    CUdeviceptr arena = 0, addresses[ST_ARGS];
    void *pin = NULL, *args[ST_ARGS];
    enum st_resource held = ST_NONE;
    int pending = 0;
    size_t used = 0;

    ST_CHECK(cuInit(0));
    ST_CHECK(cuDeviceGet(&device, 0));
    ST_CHECK(cuDevicePrimaryCtxRetain(&context, device));
    held = ST_PRIMARY;
    ST_CHECK(cuCtxPushCurrent(context));
    held = ST_PUSHED;
    ST_CHECK(cuStreamCreate(&stream, CU_STREAM_NON_BLOCKING));
    held = ST_STREAM;
    ST_CHECK(cuModuleLoadData(&module, st_image));
    held = ST_LOADED;
    ST_CHECK(cuMemAllocHost(&pin, st_pinned_bytes));
    held = ST_PINNED;
    ST_CHECK(cuMemAlloc(&arena, st_device_bytes));
    held = ST_ARENA;
    if (!arena || arena > UINT64_MAX - st_device_bytes || arena % 128u != 0) {
        status = (int)CUDA_ERROR_INVALID_VALUE;
        goto cleanup;
    }
    for (size_t i = 0; i < ST_ARGS; ++i) {
        addresses[i] = arena + st_offsets[i];
        args[i] = &addresses[i];
    }

    /* The stream owns each live prefix until its upload completes. */
    for (size_t i = 0; i < count; ++i) {
        size_t bytes = st_words[i] * sizeof(st_real);
        if (bytes > st_pinned_bytes - used) {
            ST_CHECK(cuStreamSynchronize(stream));
            used = 0;
        }
        unsigned char *source = (unsigned char *)pin + used;
        memcpy(source, inputs[i], bytes);
        pending = 1;
        ST_CHECK(cuMemcpyHtoDAsync(addresses[i], source, bytes, stream));
        used += bytes;
    }

    for (size_t i = 0; i < sizeof(st_stages) / sizeof(*st_stages); ++i) {
        const struct st_stage *s = &st_stages[i];
        CUfunction kernel = NULL;
        ST_CHECK(cuModuleGetFunction(&kernel, module, s->name));
        ST_CHECK(cuLaunchKernel(kernel, s->gx, s->gy, s->gz, s->bx, s->by, s->bz, 0, stream, args, NULL));
    }

    /* Stream order permits reuse of the pinned prefix for the download. */
    ST_CHECK(cuMemcpyDtoHAsync(pin, addresses[ST_INPUTS], out_bytes, stream));
    ST_CHECK(cuStreamSynchronize(stream));
    pending = 0;
    memcpy(candidate, pin, out_bytes);

cleanup:
    if (pending) st_record(&status, cuStreamSynchronize(stream));
    if (held >= ST_ARENA) st_record(&status, cuMemFree(arena));
    if (held >= ST_PINNED) st_record(&status, cuMemFreeHost(pin));
    if (held >= ST_LOADED) st_record(&status, cuModuleUnload(module));
    if (held >= ST_STREAM) st_record(&status, cuStreamDestroy(stream));
    if (held >= ST_PUSHED) {
        st_record(&status, cuCtxPopCurrent(&popped));
        if (!status && popped != context) st_record(&status, CUDA_ERROR_INVALID_CONTEXT);
    }
    if (held >= ST_PRIMARY) st_record(&status, cuDevicePrimaryCtxRelease(device));
    if (!status) memcpy(output, candidate, out_bytes);
    free(candidate);
    return status;
}

#undef ST_CHECK
#undef ST_ENTRY
"#;

#[cfg(test)]
mod tests {
    use super::*;

    fn method(source: &str) -> Function {
        crate::tensor::parse(&[("driver.sator", source)])
            .unwrap()
            .functions
            .remove(0)
    }

    fn image() -> [u8; 64] {
        let mut header = [0; 64];
        header[..9].copy_from_slice(b"\x7fELF\x02\x01\x01\x33\x07");
        header[16..20].copy_from_slice(&[2, 0, 190, 0]);
        header[48] = 75;
        header
    }

    #[test]
    fn headers_are_checked_at_the_embedding_boundary() {
        let f = method("def id(x:Tensor(F32,1,1)):Tensor(F32,1,1)\nx\nend");
        let mut data = image();
        assert!(f.emit_driver(&data).is_ok());
        for i in [0, 4, 5, 6, 7, 8, 16, 17, 18, 19] {
            data[i] ^= 1;
            assert!(f.emit_driver(&data).is_err());
            data[i] ^= 1;
        }
        assert!(f.emit_driver(&data[..63]).is_err());
        data[48] = 69;
        assert!(f.emit_driver(&data).is_err());
        data[7..9].copy_from_slice(&[65, 8]);
        data[48] = 80;
        assert!(f.emit_driver(&data).is_err());
        data[49] = 80;
        assert!(f.emit_driver(&data).is_ok());
    }

    #[test]
    fn staged_memory_has_a_limit_and_distinct_aligned_addresses() {
        let f = method(
            "def same(a:Tensor(F32,1,16777216), b:Tensor(F32,1,1)):Tensor(F32,1,16777216)\na\nend",
        );
        let text = f.emit_driver(&image()).unwrap();
        assert!(text.contains("st_pinned_bytes = 67108864ull;"));
        assert!(text.contains("st_device_bytes = 134217856ull;"));
        assert!(text.contains("st_offsets[] = {\n 0ull, 67108864ull, 67108992ull,"));
        assert_eq!(text.matches("st_image[]").count(), 1);
        assert!(!text.contains(".version ") && !text.contains("cuCtxCreate"));
    }

    #[cfg(all(target_os = "linux", target_pointer_width = "64"))]
    #[test]
    fn injected_driver_errors_never_publish_and_always_attempt_cleanup() {
        use std::fs;
        use std::process::Command;
        use std::time::{SystemTime, UNIX_EPOCH};
        let f = method(
            "def mixed(a:Tensor(F32,2,1), b:Tensor(F32,1,3)):Tensor(F32,1,1)
          mass = mul(a,b)
          sum_cols(sum_rows(transpose(mass)))
        end",
        );
        let src = f
            .emit_driver(&image())
            .unwrap()
            .replace("#include <cuda.h>", MOCK);
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("sator-driver-{}-{nonce}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        // Also force a staging wrap between inputs at a small test size.
        // Production wraps for input groups larger than 64 MiB.
        let split = src.replace("st_pinned_bytes = 20ull", "st_pinned_bytes = 12ull");
        assert_ne!(split, src);
        for (capacity, source) in [(20, src), (12, split)] {
            fs::write(dir.join("test.c"), source + HARNESS).unwrap();
            let cc = Command::new("cc")
                .arg(format!("-DCAP={capacity}"))
                .args([
                    "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "test.c", "-o", "test",
                ])
                .current_dir(&dir)
                .output()
                .unwrap();
            assert!(
                cc.status.success(),
                "{}",
                String::from_utf8_lossy(&cc.stderr)
            );
            let run = Command::new(dir.join("test")).output().unwrap();
            assert!(
                run.status.success(),
                "{}",
                String::from_utf8_lossy(&run.stderr)
            );
        }
        fs::remove_dir_all(&dir).unwrap();
    }

    #[cfg(all(target_os = "linux", target_pointer_width = "64"))]
    const MOCK: &str = r#"
#include <stdint.h>
#include <stddef.h>
#include <assert.h>
#include <string.h>
typedef int CUdevice, CUresult;
typedef void *CUcontext, *CUstream, *CUmodule, *CUfunction;
typedef uint64_t CUdeviceptr;
enum { CUDA_SUCCESS, CUDA_ERROR_INVALID_VALUE, CUDA_ERROR_INVALID_CONTEXT, CU_STREAM_NON_BLOCKING };
static int step, fail, owned, stage, uploads;
static unsigned char pin[CAP], first[8], ctx, stream, module, kernel;
static const unsigned char *queued[2];
static int call(void) { return ++step == fail ? 77 : 0; }
static int take(int n, void **out, void *value) {
    assert(n == owned + 1);
    if (call()) return 77;
    ++owned;
    if (out) *out = value;
    return 0;
}
static int drop(int n) { assert(n == owned); --owned; return call(); }
static int cuInit(unsigned f) { assert(!f); return call(); }
static int cuDeviceGet(int *d, int i) { assert(!i); *d = 3; return call(); }
static int cuDevicePrimaryCtxRetain(void **p, int d) { assert(d == 3); return take(1,p,&ctx); }
static int cuCtxPushCurrent(void *p) { assert(p == &ctx); return take(2,NULL,NULL); }
static int cuStreamCreate(void **s, unsigned flags) {
    assert(flags == CU_STREAM_NON_BLOCKING);
    return take(3,s,&stream);
}
static int cuModuleLoadData(void **m, const void *data) {
    assert(!memcmp(data,"\x7f""ELF",4) && !((uintptr_t)data%16));
    return take(4,m,&module);
}
static int cuMemAllocHost(void **p, size_t n) { assert(n == sizeof(pin)); return take(5,p,pin); }
static int cuMemAlloc(CUdeviceptr *d, size_t n) {
    assert(n == 512);
    *d = 4096;
    return take(6,NULL,NULL);
}
static int cuMemcpyHtoDAsync(CUdeviceptr d, const void *p, size_t n, void *s) {
    assert(s == &stream && uploads < 2 && d == 4096u+128u*uploads);
    assert(n == (uploads ? 12u : 8u));
    queued[uploads++] = p;
    return call();
}
static int cuModuleGetFunction(void **k, void *m, const char *name) {
    static const char *const names[] = {
        "st_tensor_mixed_0", "st_tensor_mixed_1", "st_tensor_mixed_2", "st_tensor_mixed"
    };
    assert(m == &module && stage < 4 && !strcmp(name,names[stage]));
    *k = &kernel;
    return call();
}
static int cuLaunchKernel(void *k, unsigned gx, unsigned gy, unsigned gz, unsigned bx,
                          unsigned by, unsigned bz, unsigned shared, void *s, void **args, void **extra) {
    assert(k == &kernel && s == &stream && !shared && !extra);
    assert(gx == 1 && gy == 1 && gz == 1 && bz == 1);
    assert(stage == 1 ? (bx == 32 && by == 8) : (bx == 256 && by == 1));
    for (unsigned i = 0; i < 4; ++i) assert(*(CUdeviceptr *)args[i] == 4096u+128u*i);
    ++stage;
    return call();
}
static int cuMemcpyDtoHAsync(void *p, CUdeviceptr d, size_t n, void *s) {
    assert(s == &stream && stage == 4 && d == 4352 && p == pin && n == 4);
    assert(uploads == 2 && !memcmp(queued[0],(float[]){1,3},8) && !memcmp(queued[1],(float[]){1,2,5},12));
    memcpy(p,(float[]){32},4);
    return call();
}
static int cuStreamSynchronize(void *s) {
    assert(s == &stream);
    if (call()) return 77;
    if (uploads == 1) {
        memcpy(first,queued[0],sizeof(first));
        queued[0] = first;
    }
    return 0;
}
static int cuMemFree(CUdeviceptr p) { assert(p == 4096); return drop(6); }
static int cuMemFreeHost(void *p) { assert(p == pin); return drop(5); }
static int cuModuleUnload(void *p) { assert(p == &module); return drop(4); }
static int cuStreamDestroy(void *p) { assert(p == &stream); return drop(3); }
static int cuCtxPopCurrent(void **out) { *out = &ctx; return drop(2); }
static int cuDevicePrimaryCtxRelease(int d) { assert(d == 3); return drop(1); }
"#;

    #[cfg(all(target_os = "linux", target_pointer_width = "64"))]
    const HARNESS: &str = r#"
int main(void) {
    float a[] = {1,3}, b[] = {1,2,5}, out[] = {8,9,10}, scratch[14] = {11};
    const float *inputs[] = {a,b};
    const size_t sizes[] = {2,3};
    assert(st_tensor_mixed(inputs,sizes,2,out+1,1,NULL,0) == -1);
    assert(st_tensor_mixed(inputs,sizes,2,a,1,scratch,14) == -2);
    assert(st_tensor_mixed(inputs,sizes,2,scratch,1,scratch,14) == -2);
    assert(st_tensor_mixed(inputs,sizes,1,out+1,1,scratch,14) == -1);
    assert(st_tensor_mixed(inputs,sizes,2,out+1,1,scratch,13) == -1);
    assert(!step && !owned);
    assert(!st_tensor_mixed(inputs,sizes,2,out+1,1,scratch,14));
    assert(!owned && out[0] == 8 && out[1] == 32 && out[2] == 10 && scratch[0] == 11);
    int calls = step;
    assert(calls == 26 + (CAP < 20));
    for (fail = 1; fail <= calls; ++fail) {
        step = stage = uploads = 0;
        out[1] = 9;
        assert(st_tensor_mixed(inputs,sizes,2,out+1,1,scratch,14) == 77);
        assert(!owned && out[0] == 8 && out[1] == 9 && out[2] == 10 && scratch[0] == 11);
    }
    return 0;
}
"#;
}
