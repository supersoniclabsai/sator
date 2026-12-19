// CUDA event comparison of the same modular 64-bit computations.
// See proof/GpuWordWidth.lean and research/gpu-word-width.md.
#include <cuda_runtime.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using U = uint32_t;
using D = uint64_t;
struct Pair { U lo, hi; };
static_assert(sizeof(D) == 8 && sizeof(U) == 4 && sizeof(uint2) == 8);

__host__ __device__ inline Pair split(D x) { return {U(x), U(x >> 32)}; }
__host__ __device__ inline D join(Pair x) { return D(x.lo) | (D(x.hi) << 32); }

enum Op { Add, Mul, Mix };
template<Op K> __host__ __device__ inline D step(D x, D y) {
    if constexpr (K == Add) return x + y;
    if constexpr (K == Mul) return x * y;
    return (x << 9) ^ x;
}
template<Op K> __device__ inline Pair step(Pair x, Pair y) {
    if constexpr (K == Add) {
        const U sum = x.lo + y.lo;
        return {sum, x.hi + y.hi + U(sum < x.lo)};
    }
    if constexpr (K == Mul) {
        const U upper = __umulhi(x.lo, y.lo) + x.hi * y.lo + x.lo * y.hi;
        return {x.lo * y.lo, upper};
    }
    return {(x.lo << 9) ^ x.lo, ((x.hi << 9) | (x.lo >> 23)) ^ x.hi};
}

// All compute kernels read and write packed, naturally aligned U64 data.
// The hardware carry control keeps both instructions in a single PTX
// statement. An internal register keeps all inputs live until addc reads
// the two high halves, even when the compiler coalesces input and output.
__device__ __forceinline__ Pair add_cc(Pair x, Pair y) {
    Pair dst;
    asm ("{ .reg .u32 tmp;\n\t"
         "add.cc.u32 tmp, %2, %4;\n\t"
         "addc.u32 %1, %3, %5;\n\t"
         "mov.u32 %0, tmp; }"
         : "=r"(dst.lo), "=r"(dst.hi)
         : "r"(x.lo), "r"(x.hi), "r"(y.lo), "r"(y.hi));
    return dst;
}

template<Op K, bool Two, bool Hardware = false>
__device__ __forceinline__ void calculate(const D* __restrict__ src,
                                           const D* __restrict__ rhs,
                                           D* __restrict__ dst, U n, U steps) {
    const U i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    const D start = src[i];
    const D increment = K == Mix ? D(0) : rhs[i];
    if constexpr (Two) {
        Pair x = split(start), y = split(increment);
        #pragma unroll 1
        for (U k = 0; k < steps; ++k) {
            if constexpr (Hardware) x = add_cc(x, y);
            else x = step<K>(x, y);
        }
        dst[i] = join(x);
    } else {
        D x = start;
        #pragma unroll 1
        for (U k = 0; k < steps; ++k) {
            x = step<K>(x, increment);
        }
        dst[i] = x;
    }
}

#define COMPUTE(name, op, pair) \
extern "C" __global__ void name(const D* x, const D* y, D* out, U n, U steps) { \
    calculate<op, pair>(x, y, out, n, steps); \
}
COMPUTE(add_u64, Add, false)
COMPUTE(add_pair, Add, true)
extern "C" __global__ void add_cc_pair(const D* x, const D* y, D* out, U n, U steps) {
    calculate<Add, true, true>(x, y, out, n, steps);
}
COMPUTE(mul_u64, Mul, false)
COMPUTE(mul_pair, Mul, true)
COMPUTE(mix_u64, Mix, false)
COMPUTE(mix_pair, Mix, true)
#undef COMPUTE

extern "C" __global__ void copy_u64(const D* __restrict__ x, D* __restrict__ out, U n) {
    const U i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) out[i] = x[i];
}
extern "C" __global__ void copy_vector(const uint2* __restrict__ x, uint2* __restrict__ out, U n) {
    const U i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) out[i] = x[i];
}
extern "C" __global__ void copy_neighbors(const U* __restrict__ x, U* __restrict__ out, U n) {
    const U i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    const U lo = x[2*i], hi = x[2*i+1];
    out[2*i] = lo;
    out[2*i+1] = hi;
}
extern "C" __global__ void copy_planes(const U* __restrict__ x, U* __restrict__ out, U n) {
    const U i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    const U lo = x[i], hi = x[n+i];
    out[i] = lo;
    out[n+i] = hi;
}

static void check(cudaError_t result) {
    if (result != cudaSuccess) throw std::runtime_error(cudaGetErrorString(result));
}

struct Buffer {
    D* p = nullptr;
    explicit Buffer(size_t n) {
        check(cudaMalloc(&p, n*sizeof(D)));
        if (uintptr_t(p) % 256) throw std::runtime_error("unexpected allocation alignment");
    }
    Buffer(const Buffer&) = delete;
    Buffer& operator=(const Buffer&) = delete;
    ~Buffer() { if (p) cudaFree(p); }
};

struct Clock {
    cudaEvent_t begin{}, end{};
    Clock() { check(cudaEventCreate(&begin)); check(cudaEventCreate(&end)); }
    Clock(const Clock&) = delete;
    ~Clock() { cudaEventDestroy(end); cudaEventDestroy(begin); }
    template<typename F> double batch(U count, F launch) {
        check(cudaEventRecord(begin));
        for (U i = 0; i < count; ++i) launch();
        check(cudaEventRecord(end));
        check(cudaEventSynchronize(end));
        float ms = 0;
        check(cudaEventElapsedTime(&ms, begin, end));
        if (!(ms > 0)) throw std::runtime_error("invalid elapsed time");
        return double(ms)*1000/count;
    }
};

struct Kernel { const char* name; const void* ptr; };
#define ITEM(name) Kernel{#name, reinterpret_cast<const void*>(name)}
const Kernel functions[] = {ITEM(add_u64), ITEM(add_pair), ITEM(add_cc_pair), ITEM(mul_u64), ITEM(mul_pair),
    ITEM(mix_u64), ITEM(mix_pair), ITEM(copy_u64), ITEM(copy_vector),
    ITEM(copy_neighbors), ITEM(copy_planes)};
#undef ITEM
constexpr U block_sizes[] = {128, 256};
constexpr U seeds[] = {173, 123456789, 4294967295u};
constexpr U warm = 8;
constexpr U preheat = 256;
constexpr U stride = 256 / sizeof(D);
constexpr D guard = 0xa5a5a5a5a5a5a5a5ull;

void describe(cudaDeviceProp& gpu) {
    int driver, runtime;
    check(cudaDriverGetVersion(&driver));
    check(cudaRuntimeGetVersion(&runtime));
    std::printf("gpu\t%s\t%d%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n",
        gpu.name, gpu.major, gpu.minor, gpu.multiProcessorCount, gpu.warpSize,
        gpu.maxThreadsPerMultiProcessor, gpu.l2CacheSize, gpu.memoryBusWidth,
        driver, runtime);
    for (const auto& k: functions) {
        cudaFuncAttributes attr;
        check(cudaFuncGetAttributes(&attr, k.ptr));
        for (U block: block_sizes) {
            int blocks = 0;
            check(cudaOccupancyMaxActiveBlocksPerMultiprocessor(&blocks, k.ptr, block, 0));
            std::printf("resources\t%s\t%u\t%d\t%d\t%zu\t%zu\n", k.name, block, blocks,
                attr.numRegs, attr.localSizeBytes, attr.sharedSizeBytes);
        }
    }
}

template<Op K> D reference(D x, D y, U steps) {
    // Evaluate the specified recurrence using ordinary host unsigned words.
    for (U i = 0; i < steps; ++i) x = step<K>(x, y);
    return x;
}

struct Data {
    std::vector<D> a, b;
    std::vector<U> planes;
    explicit Data(U n, U seed) : a(n), b(n), planes(2*n) {
        std::mt19937_64 rng(seed);
        for (U i = 0; i < n; ++i) {
            a[i] = rng();
            b[i] = rng() | 1;
        }
        constexpr D special[] = {0, 1, ~D(0), 0xffffffff, D(1)<<63,
                                 0xffffffff00000000ull, D(1)<<32, 0x80000000ffffffffull};
        for (U i = 0; i < 8; ++i) {
            a[i] = special[i];
            b[i] = special[7-i] | 1;
        }
        // Include one zero multiplier alongside the odd random values.
        b[1] = 0;
        for (U i = 0; i < n; ++i) {
            planes[i] = split(a[i]).lo;
            planes[n+i] = split(a[i]).hi;
        }
    }
};

void validate(const Buffer& out, U pad, const std::vector<D>& expected,
              bool planar, const char* name) {
    const size_t n = expected.size();
    std::vector<U> data(2 * (pad + n + 1));
    check(cudaMemcpy(data.data(), out.p, data.size()*sizeof(U), cudaMemcpyDeviceToHost));
    const U* x = data.data() + pad*2;
    if (join({x[-2], x[-1]}) != guard || join({x[n*2], x[n*2+1]}) != guard)
        throw std::runtime_error(std::string(name) + " damaged a guard word");
    for (size_t i = 0; i < n; ++i) {
        const D actual = planar ? join({x[i], x[n+i]}) : join({x[2*i], x[2*i+1]});
        if (actual != expected[i])
            throw std::runtime_error(std::string(name) + " mismatch at " + std::to_string(i));
    }
}

template<size_t N>
void test(const Data& data, const std::vector<D>& expected, U first, U block,
          U pad, U steps, U seed, U batch, U repeats) {
    U count = U(expected.size());
    constexpr bool copy = N == 4;
    const U blocks = (count + block - 1) / block;
    const size_t bytes = count * sizeof(D);
    Buffer src(count + pad), second(count + pad);
    check(cudaMemcpy(src.p+pad, data.a.data(), bytes, cudaMemcpyHostToDevice));
    check(cudaMemcpy(second.p+pad, copy ? static_cast<const void*>(data.planes.data()) :
        static_cast<const void*>(data.b.data()), bytes, cudaMemcpyHostToDevice));
    std::array<U,N> order{};
    std::array<std::unique_ptr<Buffer>, N> out;
    for (U i = 0; i < N; ++i) {
        order[i] = i;
        out[i] = std::make_unique<Buffer>(count + pad + 1);
        check(cudaMemset(out[i]->p, 0xa5, (count + pad + 1) * sizeof(D)));
    }
    auto launch = [&](U k) {
        const void* fn = functions[first+k].ptr;
        D *a = (k == 3 && copy ? second.p : src.p) + pad;
        D *b = second.p + pad, *dst = out[k]->p + pad;
        void* computeArgs[] = {&a, &b, &dst, &count, &steps};
        void* copyArgs[] = {&a, &dst, &count};
        check(cudaLaunchKernel(fn, blocks, block, copy ? copyArgs : computeArgs, 0, nullptr));
    };
    auto verify = [&](U k) {
        check(cudaGetLastError());
        validate(*out[k], pad, expected, copy && k == 3, functions[first+k].name);
        check(cudaMemset(out[k]->p, 0xa5, (count + pad + 1) * sizeof(D)));
    };
    Clock clock;
    for (U k = 0; k < N; ++k) {
        launch(k);
        verify(k);
    }
    for (U k = 0; k < N; ++k) {
        for (U j = 0; j < warm; ++j) launch(k);
        verify(k);
    }
    // Reverse the initial order at the middle seed. For four layouts, cycle
    // through every permutation. Store every batch, including outliers.
    if (seed == seeds[1]) std::reverse(order.begin(), order.end());
    std::vector<double> samples(N*repeats);
    std::vector<U> positions(N*repeats);
    for (U r = 0; r < repeats; ++r) {
        for (U k = 0; k < N; ++k) {
            const U variant = order[k];
            positions[r*N+variant] = k;
            samples[r*N+variant] = clock.batch(batch, [&] { launch(variant); });
        }
        std::next_permutation(order.begin(), order.end());
    }
    for (U k = 0; k < N; ++k) {
        verify(k);
        std::printf("case\t%s\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t", functions[first+k].name,
            block, count, steps, (pad-stride)*8, seed, batch, warm);
        for (U i = 0; i < repeats; ++i)
            std::printf("%s%u:%.6f", i ? "," : "", positions[i*N+k], samples[i*N+k]);
        std::puts("");
    }
}

int main(int argc, char** argv) {
    try {
        if (argc != 3) throw std::runtime_error("expected steps and copy element count");
        const U steps = U(std::stoul(argv[1]));
        const U length = U(std::stoul(argv[2]));
        if (steps < 1 || steps > 1023 || !(steps & 1) || length < 262147 ||
            length % 64 || length > (1u<<24)) throw std::runtime_error("invalid benchmark size");
        cudaDeviceProp gpu{};
        check(cudaGetDeviceProperties(&gpu, 0));
        if (length * sizeof(D) <= size_t(gpu.l2CacheSize))
            throw std::runtime_error("copy buffer must exceed L2");
        describe(gpu);
        const U n = 262147;
        const Op ops[] = {Add, Mul, Mix};
        for (U seed: seeds) {
            Data data(length, seed);
            if (seed == seeds[0]) {
                // Bring the device out of idle before timing any variant.
                Buffer a(n), b(n), result(n);
                check(cudaMemcpy(a.p, data.a.data(), n*sizeof(D), cudaMemcpyHostToDevice));
                check(cudaMemcpy(b.p, data.b.data(), n*sizeof(D), cudaMemcpyHostToDevice));
                for (U i = 0; i < preheat; ++i)
                    mul_u64<<<(n + 127)/128, 128>>>(a.p, b.p, result.p, n, 513);
                check(cudaGetLastError());
                check(cudaDeviceSynchronize());
                std::printf("preheat\t%u\n", preheat);
            }
            for (Op op: ops) {
                std::vector<D> expected(n);
                for (U i = 0; i < n; ++i) {
                    const D x = data.a[i], y = data.b[i];
                    expected[i] = op == Add ? reference<Add>(x,y,steps) :
                        op == Mul ? reference<Mul>(x,y,steps) : reference<Mix>(x,y,steps);
                }
                for (U block: block_sizes) {
                    if (op == Add) test<3>(data, expected, 0, block, stride, steps, seed, 8, 12);
                    else test<2>(data, expected, 1+2*U(op), block, stride, steps, seed, 8, 12);
                }
            }
            for (U block: block_sizes) for (U pad: {stride, stride+1})
                test<4>(data, data.a, 7, block, pad, 0, seed, 4, 24);
        }
        check(cudaDeviceSynchronize());
        std::puts("verified");
    } catch (const std::exception& error) {
        std::fprintf(stderr, "%s\n", error.what());
        return 1;
    }
}
