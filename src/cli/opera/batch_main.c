/* One argument per parameter. All columns must have the same length. */
#include <stdio.h>
#include <inttypes.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

static int st_read(const char *p, uint32_t *column, size_t n) {
    for (size_t j = 0; j < n; ++j) {
        if (*p < '0' || *p > '9') return 0;
        uint32_t v = 0;
        do {
            uint32_t digit = (uint32_t)(*p++ - '0');
            if (v > (UINT32_MAX - digit) / 10u) return 0;
            v = v * 10u + digit;
        } while (*p >= '0' && *p <= '9');
        column[j] = v;
        if (j + 1 == n) return *p == '\0';
        if (*p++ != ',') return 0;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 1 || (size_t)(argc - 1) != st_arity) {
        fprintf(stderr, "expected %zu input columns\n", st_arity);
        return 1;
    }
    size_t n = 1;
    if (st_arity) {
        for (const char *p = argv[1]; *p; ++p) {
            if (*p == ',' && ++n > UINT32_MAX) return 1;
        }
    }
    size_t words = n * st_arity;
    uint32_t *data = malloc((words + n) * sizeof(*data));
    if (!data) return 1;
    uint32_t *result = data + words;
    int code = -1;
    for (size_t i = 0; i < st_arity; ++i) {
        if (!st_read(argv[i+1], data + i*n, n)) goto done;
    }
#ifdef _WIN32
    if (_setmode(_fileno(stdout), _O_BINARY) == -1) goto done;
#endif
    code = ST_ENTRY(data, words, result, n);
    if (!code) {
        for (size_t j = 0; j < n; ++j) {
            if (printf("%" PRIu32 "\n", result[j]) < 0) { code = 1; break; }
        }
        if (fflush(stdout)) code = 1;
    }
done:
    free(data);
    if (code) fprintf(stderr, "scalar CUDA batch failed (%d)\n", code);
    return code != 0;
}
