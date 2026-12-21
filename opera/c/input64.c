static Q op_arg(const char *p) {
    Q v = 0;
    if (!*p) exit(2);
    while (*p) {
        W d = (unsigned char)*p++ - 48u;
        if (d > 9 || v > (UINT64_MAX - d)/10) exit(2);
        v = 10*v + d;
    }
    return v;
}
static int op_print(Q v) {
    op_binary_stdout();
    return printf("%" PRIu64 "\n", v) < 0;
}
