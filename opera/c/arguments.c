/* Only marshal the platform strings and byte stream here. */
static void op_arguments(int argc, char **argv, W *args, W n, W lo, W hi) {
    if (argc != (int)n + 1) exit(2);
    size_t size = 0;
    for (W i = 1; i <= n; ++i) {
        size_t length = strlen(argv[i]);
        if (length >= 524287 - size) exit(2);
        size += length + 1;
    }
    Arena h = {0};
    W p = op_buffer(&h, (W)size, 0), at = p + 1;
    for (W i = 1; i <= n; ++i) {
        const unsigned char *s = (const unsigned char *)argv[i];
        do { h.m[at++] = *s; } while (*s++);
    }
    if (!rt_args(&h, p, n, lo, hi)) exit(2);
    memcpy(args, h.m + p + 1, n * sizeof(W));
    free(h.m);
}

static int op_result(W x) {
    op_binary_stdout();
    Arena h = {0};
    W p = op_buffer(&h, 11, 0);
    W n = rt_show(&h, x, p);
    for (W i = 0; i < n; ++i) if (putchar((int)h.m[p+1+i]) == EOF) exit(2);
    free(h.m);
    return 0;
}
