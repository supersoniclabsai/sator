/* OPERA binary64. Public words are raw IEEE 754 bit patterns. */
#include <stdint.h>
#include <inttypes.h>
#include <float.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef uint64_t Q;
typedef uint32_t W;
_Static_assert(sizeof(double) == sizeof(Q) && DBL_MANT_DIG == 53 &&
               DBL_MAX_EXP == 1024 && FLT_RADIX == 2, "requires IEEE binary64");
typedef struct { Q *end; int depth, fuel; } F;
static void tick(F *h) {
    if (--h->fuel < 0) exit(2);
}
static void guard(F *h, Q *v, unsigned n) {
    if (n > (size_t)(h->end - v)) exit(2);
}
static void enter(F *h, Q *v, unsigned n, unsigned end) {
    tick(h);
    if (++h->depth > 64) exit(2);
    guard(h, v, end);
    for (unsigned i = n; i < end; ++i) v[i] = 0;
}
static double fp(Q x) {
    double y;
    memcpy(&y, &x, sizeof(y));
    return y;
}
static Q rep(double x) {
    Q y;
    volatile double rounded = x;
    x = rounded;
    memcpy(&y, &x, sizeof(y));
    return y;
}
static Q sat(Q x) {
    double d = fp(x);
    if (!(d > 0.0)) return 0;
    return d >= UINT32_MAX ? UINT32_MAX : (W)d;
}
