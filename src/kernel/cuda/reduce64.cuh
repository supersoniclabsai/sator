static __device__ __forceinline__ unsigned long long st_warp64(unsigned long long v) {
    #pragma unroll
    for (int d = 16; d > 0; d >>= 1) v += __shfl_down_sync(0xffffffffu, v, d);
    return v;
}

static __global__ void st_reduce64(const StWord* data, StWord count, unsigned long long* out) {
    __shared__ unsigned long long part[4];
    const StWord tid = threadIdx.x;
    const StWord i = blockIdx.x * 128u + tid;
    uint64_t x = 0;
    if (i < count) x = data[i] | (uint64_t(data[size_t(count) + i]) << 32);
    const auto v = st_warp64(x);
    if ((tid & 31u) == 0u) part[tid >> 5] = v;
    __syncthreads();
    if (tid < 32u) {
        const auto sum = st_warp64(tid < 4u ? part[tid] : 0ull);
        if (tid == 0u) atomicAdd(out, sum);
    }
}

inline uint64_t st_sum64(StHeld data) {
    if (data.width != 2u || data.words.count != 2ull * data.n)
        throw std::runtime_error("invalid U64 reduction layout");
    if (!data.n) return 0;
    StStorage<unsigned long long> result(1);
    st_check(cudaMemset(result.p, 0, sizeof(uint64_t)));
    st_reduce64<<<static_cast<unsigned>((data.n + 127ull) / 128ull), 128>>>(data.words.p, data.n, result.p);
    st_check(cudaGetLastError());
    uint64_t sum;
    st_check(cudaMemcpy(&sum, result.p, sizeof(sum), cudaMemcpyDeviceToHost));
    return sum;
}
