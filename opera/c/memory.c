/* OPERA word machine. Vectors are offsets into a per-invocation arena. */
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint32_t W;
typedef struct { W *m; } Arena;

static W rt_alloc(Arena *, W, W, W);

static W op_buffer(Arena *h, W n, W value) {
    /* Grow zeroed backing storage. rt_alloc owns the cursor and layout. */
    const W limit = (1u << 25) + 2;
    W size = h->m ? h->m[0] + 1 : 0;
    uint64_t need = (uint64_t)n + 3 + (size ? h->m[1] : 0);
    if (need > size && need <= limit) {
        W capacity = size ? size : 256;
        while (capacity < need) capacity *= 2;
        if (capacity > limit) capacity = limit;
        W *p = realloc(h->m, capacity * sizeof(W));
        if (!p) abort();
        memset(p + size, 0, (capacity - size) * sizeof(W));
        p[0] = capacity - 1;
        h->m = p;
    }
    if (!h->m) abort();
    W ptr = rt_alloc(h, n, value, 0);
    if (!ptr) abort();
    return ptr;
}

static W op_index(Arena *h, W p, W i) {
    if (i >= h->m[p]) abort();
    return p + 1 + i;
}

static W op_rotate(W x, W y) {
    return (x << (y & 31)) | (x >> ((0u - y) & 31));
}
