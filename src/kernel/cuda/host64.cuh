// A scalar U64 has natural 8-byte alignment. Its transport is the
// same consecutive low and high words as a packed tuple.
template<> template<>
inline StInput<2>::StInput(const std::vector<uint64_t>& v) :
    memory(size(v.size())), view{memory.p, static_cast<StWord>(v.size()), 2u, 0u} {
    static_assert(sizeof(uint64_t) == 2 * sizeof(StWord));
    st_driver.upload(memory.p, v.data(), memory.count * sizeof(StWord));
}

inline uint64_t st_sum64(StHeld data) {
    if (data.width != 2u || data.words.count != 2ull * data.n)
        throw std::runtime_error("invalid U64 reduction layout");
    if (!data.n) return 0;
    const unsigned blocks = st_driver.grid(data.n);
    static const CUfunction kernel = st_driver.kernel("st_reduce64");
    StStorage<uint64_t> result(1);
    uint64_t sum = 0;
    st_driver.upload(result.p, &sum, sizeof(sum));
    void *args[] = {&data.words.p, &data.n, &result.p};
    st_driver.launch(kernel, blocks, args);
    st_driver.download(&sum, result.p, sizeof(sum));
    return sum;
}
