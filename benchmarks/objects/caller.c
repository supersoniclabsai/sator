#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
typedef uint32_t W;

#if ARITY == 2
extern W ENTRY(W, W);
#define INVOKE(p) ENTRY(p[0], p[1])
#elif ARITY == 3
extern W ENTRY(W, W, W);
#define INVOKE(p) ENTRY(p[0], p[1], p[2])
#elif ARITY == 4
extern W ENTRY(W, W, W, W);
#define INVOKE(p) ENTRY(p[0], p[1], p[2], p[3])
#else
#error unsupported arity
#endif

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) exit(2);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static W next(W *s) {
    W x = *s;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *s = x;
    return x;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    W seed = (W)strtoul(argv[1], NULL, 10);
    W n = (W)strtoul(argv[2], NULL, 10);
    static W rows[65536][4], output[65536];
    for (W i = 0; i < 65536; ++i) {
        for (int j = 0; j < 4; ++j) rows[i][j] = next(&seed);
#ifdef BOOL_FLAG
        if (i & 1u) rows[i][2] = 0;
#endif
    }
    if (n == 0) {
        for (W i = 0; i < 65536; ++i) output[i] = INVOKE(rows[i]);
        return fwrite(output, sizeof(W), 65536, stdout) != 65536;
    }
    uint64_t check = 0, start = now();
    for (W i = 0; i < n; ++i) check += INVOKE(rows[i & 1023]);
    uint64_t elapsed = now() - start;
    printf("%" PRIu64 " %" PRIu64 "\n", elapsed, check);
    return 0;
}
