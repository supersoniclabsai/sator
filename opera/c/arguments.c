static W op_argument(const char *s, W limit) {
    W n = 0;
    if (!*s) exit(2);
    while (*s) {
        W d = (unsigned char)*s++ - 48u;
        if (d > 9 || n > (UINT32_MAX - d) / 10) exit(2);
        n = 10 * n + d;
    }
    if (n > limit) exit(2);
    return n;
}
static int op_result(W x) {
    return printf("%" PRIu32 "\n", x) < 0;
}
