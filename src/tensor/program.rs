//! Command-line protocol around the checked CUDA driver library.
//! See proof/TensorProgram.lean for framing and publication.
use super::{Element, Function, Result};
use std::fmt::Write;

impl Function {
    /// Generate a C11 executable containing one trusted native device image.
    ///
    /// Supply the assembler output for this method's [Self::emit_ptx] and the
    /// target architecture. The trust requirements of [Self::emit_driver] apply.
    /// One CSV argument represents one flattened matrix. With `--raw` alone,
    /// stdin and stdout use unpadded little-endian row-major IEEE words.
    pub fn emit_gpu_program(&self, cubin: &[u8]) -> Result<String> {
        let mut source = self.emit_driver(cubin)?;
        let shape = self.output();
        let (parse, format) = match shape.element {
            Element::F32 => ("strtof", "%.9g"),
            Element::F64 => ("strtod", "%.17g"),
        };
        // Only the symbol already validated and exported by the driver is
        // interpolated here. Matrix names and argument strings stay out of C.
        let _ = writeln!(source, "\n#define ST_CALL st_tensor_{}", self.name);
        let _ = writeln!(
            source,
            "#define ST_PARSE {parse}\n#define ST_FORMAT \"{format}\""
        );
        let _ = writeln!(source, "enum {{ ST_COLUMNS = {} }};", shape.cols);
        source.push_str(PROGRAM);
        Ok(source)
    }
}

const PROGRAM: &str = r#"
#include <ctype.h>
#include <errno.h>
#include <math.h>
#include <stdio.h>
#if defined(_WIN32)
#include <fcntl.h>
#include <io.h>
#endif

#if defined(__FAST_MATH__) || (defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__ > 0)
#error "SATOR tensor programs require strict floating point"
#endif

static int st_error(const char *message) {
    fprintf(stderr, "%s\n", message);
    return EXIT_FAILURE;
}

/* Match trim() around UTF-8 fields, including Unicode White_Space.
   Each continuation is only inspected after a nonzero prefix byte. */
static const char *st_trim(const char *p) {
    for (;;) {
        const unsigned char *s = (const unsigned char *)p;
        if (isspace(s[0])) ++p;
        else if (s[0] == 0xc2 && (s[1] == 0x85 || s[1] == 0xa0)) p += 2;
        else if ((s[0] == 0xe1 && s[1] == 0x9a && s[2] == 0x80) ||
                 (s[0] == 0xe2 && s[1] == 0x80 &&
                    ((s[2] >= 0x80 && s[2] <= 0x8a) || s[2] == 0xa8 ||
                     s[2] == 0xa9 || s[2] == 0xaf)) ||
                 (s[0] == 0xe2 && s[1] == 0x81 && s[2] == 0x9f) ||
                 (s[0] == 0xe3 && s[1] == 0x80 && s[2] == 0x80)) p += 3;
        else return p;
    }
}

static int st_starts(const char *p, const char *word) {
    while (*word) {
        if (tolower((unsigned char)*p++) != *word++) return 0;
    }
    return 1;
}

/* strtof/strtod alone also accept hex floats and NaN payloads. */
static const char *st_token(const char *p) {
    if (*p == '+' || *p == '-') ++p;
    if (st_starts(p, "infinity")) return p+8;
    if (st_starts(p, "inf") || st_starts(p, "nan")) return p+3;
    int digits = 0;
    while (isdigit((unsigned char)*p)) { ++p; digits = 1; }
    if (*p == '.') {
        ++p;
        while (isdigit((unsigned char)*p)) { ++p; digits = 1; }
    }
    if (!digits) return NULL;
    if (*p == 'E' || *p == 'e') {
        ++p;
        if (*p == '+' || *p == '-') ++p;
        if (!isdigit((unsigned char)*p)) return NULL;
        do { ++p; } while (isdigit((unsigned char)*p));
    }
    return p;
}

static int st_csv(const char *p, st_real *dst, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        p = st_trim(p);
        const char *end = st_token(p);
        if (!end) return 0;
        const char *next = st_trim(end);
        if (*next != (i+1 == n ? '\0' : ',')) return 0;
        char *parsed;
        errno = 0;
        dst[i] = ST_PARSE(p, &parsed);
        if (parsed != end || (errno && errno != ERANGE)) return 0;
        if (i+1 < n) p = next+1;
    }
    return 1;
}

static int st_compute(char **args, int raw, st_real *result) {
    st_real *owned[ST_INPUTS] = { NULL }, *work = NULL;
    const st_real *inputs[ST_INPUTS];
    const char *error = NULL;
    int status = 0;
    for (size_t i = 0; i < ST_INPUTS; ++i) {
        size_t n = st_words[i], bytes = n * sizeof(st_real);
        owned[i] = malloc(bytes);
        if (!owned[i]) { error = "tensor allocation failed"; goto cleanup; }
        if (raw) {
            if (fread(owned[i], 1, bytes, stdin) != bytes) {
                error = ferror(stdin) ? "tensor input failed" : "truncated tensor input";
                goto cleanup;
            }
        } else if (!st_csv(args[i], owned[i], n)) {
            error = "invalid tensor field or element count";
            goto cleanup;
        }
        inputs[i] = owned[i];
    }
    if (raw) {
        int extra = fgetc(stdin);
        if (ferror(stdin) || (extra == EOF && !feof(stdin))) {
            error = "tensor input failed";
            goto cleanup;
        }
        if (extra != EOF) { error = "trailing tensor input"; goto cleanup; }
    }
    if (ST_WORK) {
        work = malloc(ST_WORK * sizeof(st_real));
        if (!work) { error = "tensor allocation failed"; goto cleanup; }
    }
    status = ST_CALL(inputs, st_words, ST_INPUTS, result, ST_RESULT, work, ST_WORK);
cleanup:
    free(work);
    for (size_t i = 0; i < ST_INPUTS; ++i) free(owned[i]);
    if (error) return st_error(error);
    if (status) {
        fprintf(stderr, "tensor driver failed (%d)\n", status);
        return EXIT_FAILURE;
    }
    return EXIT_SUCCESS;
}

/* Prepare every field before the first write. The final PTX stage already
   canonicalizes NaNs, including for a method returning one of its inputs. */
static int st_output(const st_real *result, int raw) {
    const void *payload = result;
    char *text = NULL;
    size_t bytes = ST_RESULT * sizeof(st_real);
    if (!raw) {
        text = malloc((size_t)ST_RESULT * 32);
        if (!text) return st_error("tensor allocation failed");
        payload = text;
        bytes = 0;
        for (size_t i = 0; i < ST_RESULT; ++i) {
            double x = result[i];
            int n;
            if (isnan(x)) n = snprintf(text+bytes, 32, "NaN");
            else if (isinf(x)) n = snprintf(text+bytes, 32, "%s", x < 0 ? "-inf" : "inf");
            else n = snprintf(text+bytes, 32, ST_FORMAT, x);
            if (n <= 0 || n >= 32) { free(text); return st_error("tensor formatting failed"); }
            bytes += (size_t)n;
            text[bytes++] = i % ST_COLUMNS + 1 == ST_COLUMNS ? '\n' : ',';
        }
    }
    int failed = fwrite(payload, 1, bytes, stdout) != bytes;
    if (fflush(stdout) != 0 || ferror(stdout)) failed = 1;
    if (fclose(stdout) != 0) failed = 1;
    free(text);
    return failed ? st_error("tensor output failed") : EXIT_SUCCESS;
}

int main(int argc, char **argv) {
    int raw = argc > 1 && strcmp(argv[1], "--raw") == 0;
    if (raw && argc != 2) return st_error("--raw expects no matrix arguments");
    if (!raw && argc != ST_INPUTS+1) return st_error("wrong number of input matrices");
#if defined(_WIN32)
    if (_setmode(_fileno(stdout), _O_BINARY) == -1 ||
        (raw && _setmode(_fileno(stdin), _O_BINARY) == -1))
        return st_error("tensor stream setup failed");
#endif
    st_real *result = malloc(ST_RESULT * sizeof(st_real));
    if (!result) return st_error("tensor allocation failed");
    int status = st_compute(argv+1, raw, result);
    if (status == EXIT_SUCCESS) status = st_output(result, raw);
    free(result);
    return status;
}
"#;
