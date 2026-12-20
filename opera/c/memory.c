/* OPERA word machine. Vectors are offsets into a per-invocation arena. */
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint32_t W;
typedef struct { W *m, next, capacity; } Arena;

static W op_buffer(Arena *h, W n, W value) {
    W pos = h->next;
    if (n >= (1u << 25) - pos) abort();
    h->next = pos + 1 + n;
    if (h->next > h->capacity) {
        W size = h->capacity ? h->capacity : 256;
        while (size < h->next) size *= 2;
        W *p = realloc(h->m, size * sizeof(W));
        if (!p) abort();
        h->m = p;
        h->capacity = size;
    }
    h->m[pos] = n;
    for (W i = 1; i <= n; ++i) h->m[pos + i] = value;
    return pos;
}

static W op_index(Arena *h, W p, W i) {
    if (i >= h->m[p]) abort();
    return p + 1 + i;
}

static W op_rotate(W x, W y) {
    return (x << (y & 31)) | (x >> ((0u - y) & 31));
}
