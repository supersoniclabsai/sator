#ifdef __CUDACC__
#define ST_INLINE __host__ __device__ inline
#else
#define ST_INLINE inline
#endif
// Shared unsigned conversion rules. Preserve ordering at 2^64 and
// exclude NaNs before the C++ integer cast.
ST_INLINE uint64_t st_word64(double x) {
    if (!(x > 0.0)) return 0;
    if (x >= 18446744073709551616.0) return UINT64_MAX;
    return static_cast<uint64_t>(x);
}
ST_INLINE double st_as_double(uint64_t x) {
    return st_as_double(static_cast<StWord>(x), static_cast<StWord>(x >> 32));
}
ST_INLINE float st_float(uint64_t x) {
#ifdef __CUDA_ARCH__
    return __ull2float_rn(x);
#else
    return static_cast<float>(x);
#endif
}
ST_INLINE double st_double(uint64_t x) {
#ifdef __CUDA_ARCH__
    return __ull2double_rn(x);
#else
    return static_cast<double>(x);
#endif
}
ST_INLINE uint64_t st_min(uint64_t a, uint64_t b) { return a <= b ? a : b; }
ST_INLINE uint64_t st_max(uint64_t a, uint64_t b) { return a >= b ? a : b; }
#undef ST_INLINE
