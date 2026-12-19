// Compile with nvcc -std=c++17 -O3 --fmad=false --ftz=false --prec-div=true --prec-sqrt=true
#include <cuda_runtime.h>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <vector>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

#if defined(__FAST_MATH__)
#error "SATOR requires strict floating point"
#endif

using StWord = uint32_t;
static_assert(sizeof(float) == 4 && sizeof(size_t) >= 8, "binary32 and 64-bit host required");

template<typename T> struct StRead {
    const T *p;
    StWord n;
    size_t stride = 1;
};
template<typename T> struct StWrite {
    T *p;
    StWord n;
    static constexpr size_t stride = 1;
    __device__ operator StRead<T>() const { return StRead<T>{p,n}; }
};

struct StRows {
    const StWord *p;
    StWord n, width;
    bool planes = false;
    __device__ StRead<StWord> row(StWord i) const {
        if (planes) return {p + i, width, n};
        return {width ? p + static_cast<size_t>(i) * width : p, width};
    }
};

static void st_check(cudaError_t result) {
    if (result != cudaSuccess) throw std::runtime_error(cudaGetErrorString(result));
}

static void st_grid(StWord n) {
    int device;
    cudaDeviceProp props{};
    st_check(cudaGetDevice(&device));
    st_check(cudaGetDeviceProperties(&props, device));
    if (props.maxThreadsPerBlock < 128 || props.maxThreadsDim[0] < 128 ||
        static_cast<uint64_t>(props.maxGridSize[0]) < (n + 127ull) / 128ull)
        throw std::runtime_error("CUDA launch exceeds device limits");
}

template<typename T> struct StStorage {
    T *p = nullptr;
    size_t count;
    explicit StStorage(size_t n): count(n) {
        static_assert(std::is_trivially_copyable<T>::value, "CUDA transfer must contain only values");
        if (n > SIZE_MAX / sizeof(T)) throw std::runtime_error("CUDA allocation size overflow");
        void *raw = nullptr;
        if (n) st_check(cudaMalloc(&raw, n * sizeof(T)));
        p = static_cast<T *>(raw);
    }
    StStorage(const StStorage&) = delete;
    StStorage& operator=(const StStorage&) = delete;
    StStorage(StStorage&& other) noexcept :
        p(std::exchange(other.p, nullptr)), count(std::exchange(other.count,0)) {}
    ~StStorage() { if (p) (void)cudaFree(p); }
    void release() {
        if (p) st_check(cudaFree(std::exchange(p, nullptr)));
        count = 0;
    }
    StRead<T> upload(const std::vector<T>& data) {
        if (count != data.size() || count > UINT32_MAX)
            throw std::runtime_error("invalid input length");
        if (count) st_check(cudaMemcpy(p, data.data(), count * sizeof(T), cudaMemcpyHostToDevice));
        return StRead<T>{p,static_cast<StWord>(count)};
    }
    std::vector<T> download() const {
        std::vector<T> data(count);
        if (count) st_check(cudaMemcpy(data.data(), p, count * sizeof(T), cudaMemcpyDeviceToHost));
        return data;
    }
};

// A producer transfers ownership into the lexical scope. Each immutable
// borrow ends when its dispatch completes. Move the shape with the data.
struct StHeld {
    StStorage<StWord> words;
    StWord n, width;
    StRead<StWord> flat() const { return {words.p,n}; }
    StRows rows() const { return {words.p,n,width,true}; }
    void exchange(StHeld& other) noexcept {
        std::swap(words.p, other.words.p);
        std::swap(words.count, other.words.count);
        std::swap(n, other.n);
        std::swap(width, other.width);
    }
};

template<typename T> struct StInput {
    StStorage<T> memory;
    StRead<T> view;
    explicit StInput(const std::vector<T>& v) : memory(v.size()), view(memory.upload(v)) {}
    explicit StInput(StRead<T> resident) : memory(0), view(resident) {}
};

// Check row lengths before copying a rectangular immutable argument.
struct StTable {
    StStorage<StWord> memory;
    StRows view;
    static size_t size(const std::vector<std::vector<StWord>>& rows) {
        if (rows.empty()) return 0;
        if (rows.size() > UINT32_MAX || rows[0].size() > UINT32_MAX)
            throw std::runtime_error("CUDA row dimensions overflow");
        for (const auto& row : rows)
            if (row.size() != rows[0].size()) throw std::runtime_error("CUDA requires equal row widths");
        return rows.size() * rows[0].size();
    }
    explicit StTable(const std::vector<std::vector<StWord>>& rows): memory(size(rows)) {
        std::vector<StWord> flat;
        flat.reserve(memory.count);
        for (const auto& row : rows) flat.insert(flat.end(), row.begin(), row.end());
        if (!flat.empty())
            st_check(cudaMemcpy(memory.p, flat.data(), memory.count * sizeof(StWord), cudaMemcpyHostToDevice));
        view = {memory.p, static_cast<StWord>(rows.size()),
                rows.empty() ? 0u : static_cast<StWord>(rows[0].size())};
    }
    explicit StTable(StRows resident) : memory(0), view(resident) {}
};

static void st_finish(const StStorage<StWord>& flags) {
    st_check(cudaGetLastError());
    st_check(cudaDeviceSynchronize());
    StWord failure;
    st_check(cudaMemcpy(&failure, flags.p, sizeof(failure), cudaMemcpyDeviceToHost));
    if (failure == 1u) throw std::runtime_error("device array index out of range");
    if (failure != 0u) throw std::runtime_error("device division by zero");
}

static __device__ __forceinline__ StWord st_warp_sum(StWord v) {
    #pragma unroll
    for (int d=16; d>0; d>>=1) v += __shfl_down_sync(0xffffffffu,v,d);
    return v;
}

// All 128 lanes participate in the shuffle and barrier. Padded lanes
// start with zero. Modular addition makes the atomic order unobservable.
static __global__ void st_reduce(const StWord* data, StWord count, StWord* out) {
    __shared__ StWord part[4];
    const StWord tid = threadIdx.x;
    const StWord i = blockIdx.x * 128u + tid;
    const StWord v = st_warp_sum(i<count ? data[i] : 0u);
    if ((tid & 31u) == 0u) part[tid>>5] = v;
    __syncthreads();
    if (tid < 32u) {
        const StWord total = st_warp_sum(tid<4u ? part[tid] : 0u);
        if (tid == 0u) atomicAdd(out,total);
    }
}

inline StWord st_sum(StHeld data) {
    if (data.width != 1u) throw std::runtime_error("invalid reduction layout");
    if (data.n < 4096u) {
        StWord sum = 0;
        for (StWord value : data.words.download()) sum += value;
        return sum;
    }
    StStorage<StWord> result(1);
    st_check(cudaMemset(result.p,0,sizeof(StWord)));
    st_reduce<<<static_cast<unsigned>((data.n+127ull)/128ull),128>>>(data.words.p,data.n,result.p);
    st_check(cudaGetLastError());
    StWord sum;
    st_check(cudaMemcpy(&sum,result.p,sizeof(sum),cudaMemcpyDeviceToHost));
    return sum;
}

#define ST_INLINE __host__ __device__ inline
// Shared binary32 operations
ST_INLINE float st_as_float(StWord x) {
#ifdef __CUDA_ARCH__
    return __uint_as_float(x);
#else
    float f;
    std::memcpy(&f, &x, sizeof(f));
    return f;
#endif
}

ST_INLINE StWord st_bits(float f) {
    if (f != f) return 0x7fc00000u;
#ifdef __CUDA_ARCH__
    return __float_as_uint(f);
#else
    StWord w;
    std::memcpy(&w, &f, sizeof(w));
    return w;
#endif
}

ST_INLINE StWord st_word(float f) {
    if (!(f > 0.0f)) return 0u;
    if (f >= 4294967296.0f) return UINT32_MAX;
    return static_cast<StWord>(f);
}

ST_INLINE float st_float(StWord w) {
#ifdef __CUDA_ARCH__
    return __uint2float_rn(w);
#else
    return static_cast<float>(w);
#endif
}

ST_INLINE StWord st_min(StWord a, StWord b) { return a <= b ? a : b; }
ST_INLINE StWord st_max(StWord a, StWord b) { return a >= b ? a : b; }
ST_INLINE float st_min(float a, float b) {
    if (a != a) return b;
    return b != b || a <= b ? a : b;
}
ST_INLINE float st_max(float a, float b) {
    if (a != a) return b;
    return b != b || a >= b ? a : b;
}

ST_INLINE float st_sqrt(float f) {
#ifdef __CUDA_ARCH__
    return __fsqrt_rn(f);
#else
    return std::sqrt(f);
#endif
}

ST_INLINE float st_add(float a, float b) {
#ifdef __CUDA_ARCH__
    return __fadd_rn(a,b);
#else
    volatile float result = a + b;
    return result;
#endif
}
ST_INLINE float st_sub(float a, float b) {
#ifdef __CUDA_ARCH__
    return __fsub_rn(a,b);
#else
    volatile float result = a - b;
    return result;
#endif
}
ST_INLINE float st_mul(float a, float b) {
#ifdef __CUDA_ARCH__
    return __fmul_rn(a,b);
#else
    volatile float result = a * b;
    return result;
#endif
}
ST_INLINE float st_div(float a, float b) {
#ifdef __CUDA_ARCH__
    return __fdiv_rn(a,b);
#else
    volatile float result = a / b;
    return result;
#endif
}

static_assert(sizeof(double) == 8, "binary64 required");
ST_INLINE double st_as_double(StWord lo, StWord hi) {
    const uint64_t w = uint64_t(lo) | (uint64_t(hi) << 32);
#ifdef __CUDA_ARCH__
    return __longlong_as_double(static_cast<long long>(w));
#else
    double f;
    std::memcpy(&f, &w, sizeof(f));
    return f;
#endif
}

ST_INLINE uint64_t st_bits64(double f) {
    if (f != f) return 0x7ff8000000000000ull;
#ifdef __CUDA_ARCH__
    return static_cast<uint64_t>(__double_as_longlong(f));
#else
    uint64_t w;
    std::memcpy(&w, &f, sizeof(w));
    return w;
#endif
}

ST_INLINE StWord st_bits_lo(double f) { return static_cast<StWord>(st_bits64(f)); }
ST_INLINE StWord st_bits_hi(double f) { return static_cast<StWord>(st_bits64(f) >> 32); }
ST_INLINE StWord st_word(double f) {
    if (!(f > 0.0)) return 0u;
    if (f >= 4294967296.0) return UINT32_MAX;
    return static_cast<StWord>(f);
}
ST_INLINE double st_double(StWord w) { return static_cast<double>(w); }
ST_INLINE double st_double(float f) { return static_cast<double>(f); }
ST_INLINE float st_float(double f) {
#ifdef __CUDA_ARCH__
    return __double2float_rn(f);
#else
    return static_cast<float>(f);
#endif
}

ST_INLINE double st_min(double a, double b) {
    if (a != a) return b;
    return b != b || a <= b ? a : b;
}
ST_INLINE double st_max(double a, double b) {
    if (a != a) return b;
    return b != b || a >= b ? a : b;
}

ST_INLINE double st_sqrt(double f) {
#ifdef __CUDA_ARCH__
    return __dsqrt_rn(f);
#else
    return std::sqrt(f);
#endif
}

ST_INLINE double st_add(double a, double b) {
#ifdef __CUDA_ARCH__
    return __dadd_rn(a,b);
#else
    volatile double result = a + b;
    return result;
#endif
}
ST_INLINE double st_sub(double a, double b) {
#ifdef __CUDA_ARCH__
    return __dsub_rn(a,b);
#else
    volatile double result = a - b;
    return result;
#endif
}
ST_INLINE double st_mul(double a, double b) {
#ifdef __CUDA_ARCH__
    return __dmul_rn(a,b);
#else
    volatile double result = a * b;
    return result;
#endif
}
ST_INLINE double st_div(double a, double b) {
#ifdef __CUDA_ARCH__
    return __ddiv_rn(a,b);
#else
    volatile double result = a / b;
    return result;
#endif
}
#undef ST_INLINE
