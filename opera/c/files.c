#ifdef _WIN32
#include <io.h>
#include <fcntl.h>
#else
#include <sys/stat.h>
#endif

static int op_host(Arena *h, int argc, char **argv) {
    const W limit = 524288;
    W input = op_buffer(h, limit - 1, 0);
    W n = 1;
    for (int i = 0; i < argc; ++i) {
        const unsigned char *s = (const unsigned char *)argv[i];
        do {
            if (n >= 65536) return 2;
            h->m[input + ++n] = *s;
        } while (*s++);
    }
    h->m[input + 1] = n - 1;
    h->m[input] = n;
    W p = op_entry(h, input), plan[202];
    if (h->m[p] != 202) return 2;
    memcpy(plan, &h->m[p + 1], sizeof(plan));
    if (plan[137] > 64 || (plan[2] && plan[2] >= (W)argc)) return 2;
    for (W i = 0; i < plan[137]; ++i) {
        if (plan[138+i] >= (W)argc) return 2;
        FILE *f = fopen(argv[plan[138+i]], "rb");
        if (!f) return 2;
        if (i || plan[0] == 13) {
            if (n >= limit - 1) { fclose(f); return 2; }
            h->m[input + ++n] = plan[0] == 13 ? 256 : 10;
        }
        int c;
        while ((c = fgetc(f)) != EOF) {
            if (n >= limit - 1) { fclose(f); return 2; }
            h->m[input + ++n] = (W)c;
        }
        int bad = ferror(f);
        if (fclose(f) || bad) return 2;
    }
    if (!plan[137]) h->m[input + ++n] = 10;
    if (n == h->m[input + 1] + 1) return 2;
    h->m[input] = n;
    p = op_entry(h, input);
    W size = h->m[p];
    if (!size) return 2;
    if (plan[0] == 3 || (plan[0] == 13 && size == 1 && h->m[p+1] == 256)) return 0;
    for (W i = 1; i <= size; ++i) if (h->m[p+i] > 255) return 2;
    FILE *out = plan[2] ? fopen(argv[plan[2]], "wbx") : stdout;
    if (!out) return 2;
#ifdef _WIN32
    if (out == stdout && _setmode(_fileno(out), _O_BINARY) == -1) return 2;
#endif
    for (W i = 1; i <= size; ++i) {
        if (fputc((int)h->m[p+i], out) == EOF) { fclose(out); return 2; }
    }
    if (fclose(out)) return 2;
#ifndef _WIN32
    if (plan[2] && plan[6] && chmod(argv[plan[2]], 0755)) return 2;
#endif
    return 0;
}

int main(int argc, char **argv) {
    Arena h = {0};
    int result = op_host(&h, argc - 1, argv + 1);
    free(h.m);
    return result;
}
