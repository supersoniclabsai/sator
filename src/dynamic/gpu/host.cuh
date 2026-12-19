// One closed native executable. All child selection and arithmetic run on
// the GPU. The host only allocates space and fences the layer transitions.
#include <cuda.h>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <new>
#include <stdexcept>
#include <system_error>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

namespace {
using Word = std::uint32_t;
static_assert(sizeof(CUdeviceptr) == 8 && sizeof(size_t) == 8 && sizeof(unsigned) == 4);
static_assert(Arity <= 16 && Fields <= 35 && Capacity <= 65536);
static_assert(Word(Depth) * 2 < 65536 && MaxChildren <= 16);
constexpr size_t Meta = 8;
constexpr size_t Plane = Capacity * sizeof(Word);

void check(CUresult result) {
    if (result == CUDA_SUCCESS) return;
    const char* text = nullptr;
    if (cuGetErrorString(result, &text) != CUDA_SUCCESS || !text)
        throw std::runtime_error("CUDA driver error");
    throw std::runtime_error(text);
}

struct Layer {
    Word start, count;
};

// This object owns one balanced retain/push and a private ordered stream.
// Synchronous error handling never publishes a partially computed answer.
struct Device {
    CUdevice device{};
    CUcontext context{};
    CUmodule module{};
    CUstream stream{};
    CUfunction open{}, walk{}, join{};
    CUdeviceptr heap{}, meta{};
    Word* data{};
    bool pushed = false;
    CUresult error = CUDA_SUCCESS;

    Device() = default;
    Device(const Device&) = delete;
    Device& operator=(const Device&) = delete;
    ~Device() { close(); }

    void record(CUresult code) noexcept {
        if (error == CUDA_SUCCESS) error = code;
    }
    void close() noexcept {
        if (stream) {
            record(cuStreamSynchronize(stream));
            record(cuStreamDestroy(stream));
            stream = nullptr;
        }
        if (meta) { record(cuMemFree(meta)); meta = 0; }
        if (heap) { record(cuMemFree(heap)); heap = 0; }
        if (data) { record(cuMemFreeHost(data)); data = nullptr; }
        if (module) { record(cuModuleUnload(module)); module = nullptr; }
        if (pushed) {
            CUcontext old = nullptr;
            record(cuCtxPopCurrent(&old));
            if (old != context) record(CUDA_ERROR_INVALID_CONTEXT);
            pushed = false;
        }
        if (context) {
            record(cuDevicePrimaryCtxRelease(device));
            context = nullptr;
        }
    }
    void start(const std::array<Word, Arity>& args) {
        check(cuInit(0));
        check(cuDeviceGet(&device, 0));
        CUcontext retained = nullptr;
        check(cuDevicePrimaryCtxRetain(&retained, device));
        context = retained;
        check(cuCtxPushCurrent(context));
        pushed = true;
        check(cuModuleLoadData(&module, Image));
        check(cuModuleGetFunction(&open, module, "st_net_open"));
        check(cuModuleGetFunction(&walk, module, "st_net_walk"));
        check(cuModuleGetFunction(&join, module, "st_net_join"));
        check(cuStreamCreate(&stream, CU_STREAM_NON_BLOCKING));
        check(cuMemAlloc(&heap, Fields * Plane));
        check(cuMemAlloc(&meta, Meta * sizeof(Word)));
        void* pinned = nullptr;
        constexpr size_t Size = (Meta + 1 + Arity) * sizeof(Word);
        check(cuMemAllocHost(&pinned, Size));
        data = ::new(pinned) Word[Meta + 1 + Arity]{};
        data[2] = 1;  // external output
        data[3] = 1;  // final interaction
        data[Meta] = Entry;
        for (size_t i = 0; i < args.size(); ++i) data[Meta + 1 + i] = args[i];
        check(cuMemcpyHtoDAsync(meta, data, Meta * sizeof(Word), stream));
        check(cuMemcpyHtoDAsync(heap, data + Meta, sizeof(Word), stream));
        for (size_t i = 0; i < args.size(); ++i)
            check(cuMemcpyHtoDAsync(heap + (3+i)*Plane, data + Meta+1+i, sizeof(Word), stream));
    }
    void launch(CUfunction function, Layer layer, Word credit = 0) {
        if (!layer.count || layer.start > Capacity || layer.count > Capacity - layer.start)
            throw std::runtime_error("invalid recursive GPU slice");
        void* params[] = {&heap, &meta, &layer.start, &layer.count, &credit};
        const unsigned grid = (layer.count + Block-1) / Block;
        check(cuLaunchKernel(function, grid, 1, 1, Block, 1, 1, 0, stream, params, nullptr));
    }
    void status() {
        check(cuMemcpyDtoHAsync(data, meta, Meta * sizeof(Word), stream));
        check(cuStreamSynchronize(stream));
        if (data[0] & 1u) throw std::runtime_error("net node limit exhausted on GPU");
        if (data[0] & 2u) throw std::runtime_error("net interaction limit exhausted");
        if (data[0] || data[2] > Capacity || data[3] > Steps)
            throw std::runtime_error("invalid recursive GPU state");
    }
};

unsigned bit_count(Word x) {
    unsigned n = 0;
    while (x) { x &= x-1; ++n; }
    return n;
}

Word evaluate(int argc, char** argv) {
    const Word one = 1;
    if (*reinterpret_cast<const unsigned char*>(&one) != 1)
        throw std::runtime_error("GPU requires a little-endian host");
    if (argc != int(Arity + 1)) throw std::runtime_error("wrong net argument count");
    std::array<Word, Arity> args{};
    for (size_t i = 0; i < args.size(); ++i) {
        const char* first = argv[i+1];
        if (*first == '+') ++first;
        const char* last = first + std::strlen(first);
        auto parsed = std::from_chars(first, last, args[i]);
        if (parsed.ec != std::errc() || parsed.ptr != last)
            throw std::runtime_error("invalid unsigned argument");
        if (((BoolInputs >> i) & 1u) && args[i] > 1)
            throw std::runtime_error("expected Bool encoded as 0 or 1");
    }

    Device dev;
    dev.start(args);
    std::array<Layer, Depth> layers{};
    unsigned depth = 0;
    Layer next{0, 1};
    Word retained = 1;
    while (MaxChildren && next.count < Width && depth < Depth) {
        // Every lane gets space for at least 24 worst-case frames if
        // opening this layer. A smaller launch keeps more space per lane.
        const auto fan = std::uint64_t(next.count) * MaxChildren;
        if (retained + MaxCharge * (next.count + 24ull * fan) > Capacity) break;
        check(cuMemsetD32Async(dev.meta + sizeof(Word), 0, 1, dev.stream));
        dev.launch(dev.open, next);
        dev.status();
        const Word spawned = dev.data[1];
        if (spawned > fan) throw std::runtime_error("invalid recursive GPU fanout");
        retained = dev.data[2];
        if (!spawned) { next.count = 0; break; }
        layers[depth++] = next;
        next = {next.start + next.count, spawned};
    }
    if (next.count) {
        const Word credit = (Capacity - retained) / next.count;
        dev.launch(dev.walk, next, credit);
        dev.status();
        if (dev.data[6] != next.count)
            throw std::runtime_error("incomplete recursive GPU frontier");
    }
    // A join never observes an unfinished child or an error sentinel.
    const unsigned opened = depth;
    while (depth) {
        dev.launch(dev.join, layers[--depth]);
        dev.status();
    }
    check(cuMemcpyDtoHAsync(dev.data + Meta, dev.heap + 2*Plane, sizeof(Word), dev.stream));
    check(cuStreamSynchronize(dev.stream));
    const Word answer = dev.data[Meta];
    if (BoolOutput && answer > 1) throw std::runtime_error("invalid Boolean result");
    const Word calls = dev.data[4], ticks = dev.data[3], active = dev.data[5];
    const unsigned sms = bit_count(dev.data[7]);
    dev.close();
    check(dev.error);
    const char* stats = std::getenv("ROTAS_NET_GPU_STATS");
    if (stats && std::strcmp(stats, "1") == 0)
        std::fprintf(stderr,
            "gpu layers=%u frontier=%u warp_active=%u sms_at_least=%u calls=%u steps=%u\n",
            opened, unsigned(next.count), unsigned(active), sms, unsigned(calls), unsigned(ticks));
    return answer;
}
} // namespace

int main(int argc, char** argv) {
    try {
#ifdef _WIN32
        if (_setmode(_fileno(stdout), _O_BINARY) == -1) return 1;
#endif
        const Word value = evaluate(argc, argv);
        if (std::printf("%u\n", unsigned(value)) < 0 || std::fflush(stdout) != 0) return 1;
        return 0;
    } catch (const std::exception& error) {
        std::fprintf(stderr, "%s\n", error.what());
        return 1;
    }
}
