/* Independent LLVM reference for a host with Clang and no rustc. */
#include <stdint.h>
typedef uint32_t W;

#if defined(ripple)
W st_ripple(W x, W y, W cin) { return (x & 15) + (y & 15) + (cin & 1); }
#elif defined(linked)
W st_main(W x, W y, W flag) { return (x + y + 1 + !!flag) & 15; }
#elif defined(curve)
W st_curve(W x, W a, W b, W c) { return (x * a + b) * x + c; }
#elif defined(luma)
W st_luma(W r, W g, W b) {
    return (77 * (r & 255) + 150 * (g & 255) + 29 * (b & 255) + 128) >> 8;
}
#elif defined(morton)
static W spread(W x) {
    W a = x & 0xffff, b = (a | (a << 8)) & 0x00ff00ff;
    W c = (b | (b << 4)) & 0x0f0f0f0f, d = (c | (c << 2)) & 0x33333333;
    return (d | (d << 1)) & 0x55555555;
}
W st_morton(W x, W y) { return spread(x) | (spread(y) << 1); }
#elif defined(saturate)
W st_saturate(W x, W y) { return x + y < x ? UINT32_MAX : x + y; }
#elif defined(address)
W st_address(W x, W y, W width) { return (x + y * width) * 4 + 2048; }
#elif defined(distance)
W st_distance(W x, W y, W u, W v) { return (x - u) * (x - u) + (y - v) * (y - v); }
#else
#error unknown method
#endif
