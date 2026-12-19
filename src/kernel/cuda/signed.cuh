// Shared C++17 host and device arithmetic on unsigned bit patterns.
// See proof/SignedGpu.lean. The caller checks division by zero first.
#ifdef __CUDACC__
#define ST_SIGNED __host__ __device__ inline
#else
#define ST_SIGNED inline
#endif

template<class T> ST_SIGNED T st_sign() {
    static_assert(std::is_unsigned<T>::value && (sizeof(T) == 4 || sizeof(T) == 8));
    return T{1} << (sizeof(T) * 8 - 1);
}
template<class T> ST_SIGNED bool st_negative(T x) { return x >= st_sign<T>(); }
template<class T> ST_SIGNED T st_key(T x) { return x + st_sign<T>(); }
template<class T> ST_SIGNED T st_magnitude(T x) { return st_negative(x) ? T{0} - x : x; }
template<class T> ST_SIGNED T st_smin(T x, T y) { return st_key(x) < st_key(y) ? x : y; }
template<class T> ST_SIGNED T st_smax(T x, T y) { return st_key(x) < st_key(y) ? y : x; }

template<class T> ST_SIGNED T st_sdiv(T x, T y) {
    const T divisor = st_magnitude(y);
    const T q = st_magnitude(x) / (divisor == 0 ? T{1} : divisor);
    return st_negative(x) != st_negative(y) ? T{0} - q : q;
}
template<class T> ST_SIGNED T st_srem(T x, T y) {
    const T divisor = st_magnitude(y);
    const T r = st_magnitude(x) % (divisor == 0 ? T{1} : divisor);
    return st_negative(x) ? T{0} - r : r;
}
template<class T> ST_SIGNED T st_sshr(T x, StWord count) {
    const StWord n = count & (sizeof(T) == 4 ? 31u : 63u);
    return st_negative(x) ? ~((~x) >> n) : x >> n;
}
ST_SIGNED uint64_t st_extend(StWord x) {
    return st_negative(x) ? ~static_cast<uint64_t>(~x) : static_cast<uint64_t>(x);
}

// Converting binary32 to binary64 is exact. The bounds are powers of two.
// Keep floating-to-integer casts strictly inside the representable range.
template<class T> ST_SIGNED T st_from_float(double x) {
    const T high = st_sign<T>();
    const double limit = static_cast<double>(high);
    if (x != x) return T{0};
    if (x >= limit) return high - 1;
    if (x <= -limit) return high;
    return x < 0.0 ? T{0} - static_cast<T>(-x) : static_cast<T>(x);
}
template<class T> ST_SIGNED float st_sfloat(T x) {
    const float value = st_float(st_magnitude(x));
    return st_negative(x) ? -value : value;
}
template<class T> ST_SIGNED double st_sdouble(T x) {
    const double value = st_double(st_magnitude(x));
    return st_negative(x) ? -value : value;
}
#undef ST_SIGNED
