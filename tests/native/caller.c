#include <assert.h>
#include <stdint.h>

typedef uint32_t W;
extern W st_rotate(W);
extern W st_shared(W,W,W,W);
extern W st_masks(W,W);
extern W st_ripple(W,W,W);
extern W st_mix(W,W,W,W,W,W,W,W,W);
extern W stl_uuuuuuuuub_mix(W,W,W,W,W,W,W,W,W);
extern W st_identity(W);
extern W stl_bb_identity(W);
extern W st_wide(W,W,W,W,W,W,W,W,W,W,W,W,W,W,W,W,W,W);
extern W st_spill(W);
extern W st_positions(W,W,W,W,W,W,W,W,W);
extern W st_predicate(W,W,W,W,W,W);
extern W st_swapped(W,W,W);
extern W st_short(W,W,W,W,W,W);
extern W st_choices(W,W,W);

int main(void) {
    const W truth[] = {0, 1, 256, 0x80000000u, UINT32_MAX};
    for (int i=0;i<5;i++) for (int j=0;j<5;j++) for (int k=0;k<5;k++) {
        W a = truth[i], e = truth[j], h = truth[k];
        assert(st_identity(a) == !!a && stl_bb_identity(a) == !!a);
        assert(st_positions(a,UINT32_MAX,11,12,e,13,37,h,3) == (((!!a) ^ (!!e) ^ (!!h)) ? 2u : 37u));
    }
    for (W i=0;i<512;i++) {
        W x = i&15, y = (i>>4)&15, c = i>>8;
        assert(st_ripple(x,y,c) == x+y+c);
        W a = (x+y)&15, b = (x*y)&15;
        W expected = x <= 12 ? (a & y) ^ (b | x) : (b >> 1) + (a << 2);
        assert(st_masks(x+256,y+512) == (expected & 15));
    }
    W x = 0;
    for (W i=0;i<65536;i++) {
        W a=x*3, b=x*5, c=x*7, d=x*11, e=x*13, f=x*17, g=x*19, h=x*23;
        W q = (i&1) ? x : 0;
        W total = a * (b + c);
        W rot = (total << 13) | (total >> 19);
        assert(st_rotate(total) == rot);
        assert(st_shared(a,b,c,q) == (q ? rot ^ (total+b) : (b-total) ^ (total>>1)));
        W want = q ? a*b+c*d+e*f+g*h : h;
        assert(st_mix(a,b,c,d,e,f,g,h,q) == want);
        assert(stl_uuuuuuuuub_mix(a,b,c,d,e,f,g,h,q) == want);
        assert(st_wide(a,b,c,d,e,f,g,h,1,2,3,4,5,6,7,8,x,q)
               == (q ? a+b+c+d+e+f+g+h+36+x : 86u-x));
        assert(st_spill(x) == ((a+b) ^ (c+d)) + ((e^f) + (g^h)) + ((g<h ? f : e)^a));
        assert(st_predicate(a,b,c,d,e,f) == (((f>=128) & (d!=e)) | ((a==c) ^ (b<=d))));
        assert(st_swapped(a,b,c) == (a-128<c ? (a-128)^(b+127) : UINT32_MAX));
        W lo = f * 4294967168u, hi = e * 4294967167u;
        assert(st_short(a,b,c,d,e,f) == (((d<UINT32_MAX) ^ (lo>hi)) ? (a|b)&c : hi));
        W v = 123>=a ? 200 : b;
        assert(st_choices(a,b,q) == (v == (q ? a : b) ? v : b));
        x = x * 1664525u + 1013904223u;
    }
}
