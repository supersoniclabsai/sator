// Standalone C++17 host. Link the CUDA driver, not the CUDA runtime.
#include <cuda.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <limits>
#include <new>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <vector>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
#if defined(__FAST_MATH__) || (defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__ > 0)
#error "SATOR requires strict floating point"
#endif

using StWord = uint32_t;
static_assert(sizeof(float) == 4 && std::numeric_limits<float>::is_iec559,
              "IEEE binary32 required");
static_assert(sizeof(StWord) == 4 && sizeof(size_t) == 8 && sizeof(CUdeviceptr) == 8,
              "64-bit device and host required");
static const void *st_native_image();

static void st_check(CUresult result) {
    if (result == CUDA_SUCCESS) return;
    const char *text = nullptr;
    if (cuGetErrorString(result, &text) != CUDA_SUCCESS || !text)
        throw std::runtime_error("CUDA driver error");
    throw std::runtime_error(text);
}

// The closed program has one host thread. A single context, module and
// default stream are shared by every dispatch. An empty map opens nothing.
struct StDriver {
    CUdevice device{};
    CUcontext context = nullptr;
    CUmodule module = nullptr;
    CUresult failed = CUDA_SUCCESS;
    bool pushed = false;
    bool pending = false;
    int maxGrid = 0;

    void record(CUresult result) noexcept {
        if (failed == CUDA_SUCCESS) failed = result;
    }
    void open() {
        st_check(failed);
        if (module) return;
        const StWord one = 1;
        if (*reinterpret_cast<const unsigned char *>(&one) != 1)
            throw std::runtime_error("CUDA host requires little endian storage");
        // This standalone process submits to one ordered stream. Preserve
        // explicit settings and never apply this policy to a shared library.
        if (!std::getenv("CUDA_DEVICE_MAX_CONNECTIONS")) {
#ifdef _WIN32
            if (_putenv_s("CUDA_DEVICE_MAX_CONNECTIONS", "1") != 0)
#else
            if (setenv("CUDA_DEVICE_MAX_CONNECTIONS", "1", 0) != 0)
#endif
                throw std::runtime_error("cannot configure the CUDA work queues");
        }
        st_check(cuInit(0));
        st_check(cuDeviceGet(&device, 0));
        CUcontext local = nullptr;
        st_check(cuDevicePrimaryCtxRetain(&local, device));
        context = local;
        st_check(cuCtxPushCurrent(context));
        pushed = true;
        int threads = 0, x = 0, warp = 0;
        st_check(cuDeviceGetAttribute(&threads, CU_DEVICE_ATTRIBUTE_MAX_THREADS_PER_BLOCK, device));
        st_check(cuDeviceGetAttribute(&x, CU_DEVICE_ATTRIBUTE_MAX_BLOCK_DIM_X, device));
        st_check(cuDeviceGetAttribute(&maxGrid, CU_DEVICE_ATTRIBUTE_MAX_GRID_DIM_X, device));
        st_check(cuDeviceGetAttribute(&warp, CU_DEVICE_ATTRIBUTE_WARP_SIZE, device));
        if (threads < 128 || x < 128 || warp != 32 || maxGrid < 1)
            throw std::runtime_error("CUDA device does not support the worker layout");
        CUmodule image = nullptr;
        st_check(cuModuleLoadData(&image, st_native_image()));
        module = image;
    }
    unsigned grid(StWord n) {
        open();
        const unsigned blocks = static_cast<unsigned>((n + 127ull) / 128ull);
        if (!blocks || blocks > static_cast<unsigned>(maxGrid))
            throw std::runtime_error("CUDA launch exceeds device limits");
        return blocks;
    }
    CUfunction kernel(const char *name) const {
        CUfunction entry = nullptr;
        st_check(cuModuleGetFunction(&entry, module, name));
        return entry;
    }
    void launch(CUfunction entry, unsigned blocks, void **args) {
        pending = true;
        st_check(cuLaunchKernel(entry, blocks, 1, 1, 128, 1, 1, 0, nullptr, args, nullptr));
    }
    void clear(CUdeviceptr p) {
        pending = true;
        st_check(cuMemsetD32(p, 0, 1));
    }
    void upload(CUdeviceptr dst, const void *src, size_t bytes) {
        if (!bytes) return;
        pending = true;
        st_check(cuMemcpyHtoD(dst, src, bytes));
    }
    void download(void *dst, CUdeviceptr src, size_t bytes) {
        if (!bytes) return;
        st_check(cuMemcpyDtoH(dst, src, bytes));
        pending = false;
    }
    void settle() noexcept {
        if (pending) {
            record(cuStreamSynchronize(nullptr));
            pending = false;
        }
    }
    void drop(CUdeviceptr p) noexcept {
        settle();
        record(cuMemFree(p));
    }
    void close() noexcept {
        settle();
        if (module) record(cuModuleUnload(std::exchange(module, nullptr)));
        if (pushed) {
            CUcontext old = nullptr;
            record(cuCtxPopCurrent(&old));
            if (failed == CUDA_SUCCESS && old != context) record(CUDA_ERROR_INVALID_CONTEXT);
            pushed = false;
        }
        if (context) {
            record(cuDevicePrimaryCtxRelease(device));
            context = nullptr;
        }
    }
};

static StDriver st_driver;
struct StSession {
    ~StSession() { st_driver.close(); }
    void finish() {
        st_driver.close();
        st_check(st_driver.failed);
    }
};

template<typename T> struct StStorage {
    CUdeviceptr p = 0;
    size_t count;
    explicit StStorage(size_t n): count(n) {
        static_assert(std::is_trivially_copyable_v<T>, "device storage requires scalar fields");
        if (n > SIZE_MAX / sizeof(T)) throw std::runtime_error("CUDA allocation size overflow");
        if (n) st_check(cuMemAlloc(&p, n * sizeof(T)));
    }
    StStorage(const StStorage&) = delete;
    StStorage& operator=(const StStorage&) = delete;
    StStorage(StStorage&& other) noexcept :
        p(std::exchange(other.p, 0)), count(std::exchange(other.count, 0)) {}
    ~StStorage() { if (p) st_driver.drop(p); }
    void release() {
        if (p) st_driver.drop(std::exchange(p, 0));
        count = 0;
        st_check(st_driver.failed);
    }
    std::vector<T> download() const {
        std::vector<T> data(count);
        st_driver.download(data.data(), p, count * sizeof(T));
        return data;
    }
};

// Only for a complete, single-use U32 map copied into a fresh buffer.
// The device never sees this descriptor. A failed transfer is never retried.
struct StSlice {
    StWord length, fill, offset;
    bool active;

    std::vector<StWord> receive(const StStorage<StWord>& words, StWord n) const {
        if (n == 0 || words.count != n)
            throw std::runtime_error("invalid CUDA download extent");
        std::vector<StWord> dst;
        if (offset <= length && n <= length - offset && length <= dst.max_size()) {
            // Construct all elements before handing out a pointer, including
            // both margins and the range the synchronous copy will replace.
            try {
                dst.assign(length, fill);
            } catch (const std::bad_alloc&) {
                // Fall back to the original allocation and error order.
            }
            if (dst.size() == length) {
                st_driver.download(dst.data() + offset, words.p, size_t(n) * sizeof(StWord));
                return dst;
            }
        }
        // A bad interval can fail after a prefix of successful assignments.
        // Preserve wrapping index arithmetic and the first checked failure.
        auto source = words.download();
        std::vector<StWord> result(length, fill);
        for (StWord i = 0; i < n; ++i) result.at(offset + i) = source.at(i);
        return result;
    }
};

struct StView {
    CUdeviceptr p;
    StWord n, width, planes;
};
struct StHeld {
    StStorage<StWord> words;
    StWord n, width;
    StView packed() const {
        if (words.count != static_cast<size_t>(n) * width)
            throw std::runtime_error("invalid CUDA resident extent");
        return {words.p, n, width, 1u};
    }
    StView rows() const { return packed(); }
    StView flat() const { return packed(); }
    void exchange(StHeld& other) noexcept {
        std::swap(words.p, other.words.p);
        std::swap(words.count, other.words.count);
        std::swap(n, other.n);
        std::swap(width, other.width);
    }
};

template<StWord Width> struct StInput {
    StStorage<StWord> memory;
    StView view;
    static size_t size(size_t n) {
        if (n > UINT32_MAX) throw std::runtime_error("invalid CUDA input length");
        return n * Width;
    }
    template<typename T>
    explicit StInput(const std::vector<T>& v) :
        memory(size(v.size())), view{memory.p, static_cast<StWord>(v.size()), Width, 0u} {
        static_assert(std::is_standard_layout_v<T> && std::is_trivially_copyable_v<T> &&
                      sizeof(T) == Width * sizeof(StWord) &&
                      (alignof(T) == alignof(StWord) || std::is_same_v<T, double>),
                      "CUDA arguments need packed 32-bit fields");
        st_driver.upload(memory.p, v.data(), memory.count * sizeof(StWord));
    }
    explicit StInput(StView resident) : memory(0), view(resident) {
        if (view.width != Width) throw std::runtime_error("invalid CUDA resident width");
    }
};

struct StTable {
    StStorage<StWord> memory;
    StView view;
    static size_t size(const std::vector<std::vector<StWord>>& rows) {
        if (rows.empty()) return 0;
        if (rows.size() > UINT32_MAX || rows[0].size() > UINT32_MAX)
            throw std::runtime_error("CUDA row dimensions overflow");
        for (const auto& row : rows)
            if (row.size() != rows[0].size()) throw std::runtime_error("CUDA requires equal row widths");
        return rows.size() * rows[0].size();
    }
    explicit StTable(const std::vector<std::vector<StWord>>& rows) : memory(size(rows)) {
        std::vector<StWord> flat;
        flat.reserve(memory.count);
        for (const auto& row : rows) flat.insert(flat.end(), row.begin(), row.end());
        st_driver.upload(memory.p, flat.data(), memory.count * sizeof(StWord));
        view = {memory.p, static_cast<StWord>(rows.size()),
                rows.empty() ? 0u : static_cast<StWord>(rows[0].size()), 0u};
    }
    explicit StTable(StView resident) : memory(0), view(resident) {}
};

inline void st_finish(const StStorage<StWord>& flags) {
    StWord failure = 0;
    st_driver.download(&failure, flags.p, sizeof(failure));
    if (failure == 1u) throw std::runtime_error("device array index out of range");
    if (failure != 0u) throw std::runtime_error("device division by zero");
}

inline StWord st_sum(StHeld data) {
    if (data.width != 1u || data.words.count != data.n)
        throw std::runtime_error("invalid reduction layout");
    if (data.n < 4096u) {
        StWord sum = 0;
        for (StWord value : data.words.download()) sum += value;
        return sum;
    }
    const unsigned blocks = st_driver.grid(data.n);
    static const CUfunction kernel = st_driver.kernel("st_reduce");
    StStorage<StWord> result(1);
    st_driver.clear(result.p);
    void *args[] = {&data.words.p, &data.n, &result.p};
    st_driver.launch(kernel, blocks, args);
    StWord sum = 0;
    st_driver.download(&sum, result.p, sizeof(sum));
    return sum;
}
