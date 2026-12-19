// Device integration test. Run through check_cuda.py.
#include "layer.cu"
#include <cuda.h>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <vector>
#ifdef _WIN32
#include <windows.h>
#else
#include <dlfcn.h>
#endif

extern "C" int st_tensor_edge(const float *const *, const size_t *, size_t,
                              float *, size_t, float *, size_t, cudaStream_t);

#define CUDA(x) do { if (int e = (int)(x)) { fprintf(stderr, "CUDA error %d at line %d\n", e, __LINE__); std::exit(1); } } while (0)

template<class T>
struct Device {
    T *data;
    explicit Device(size_t n) { CUDA(cudaMalloc(&data, n * sizeof(T))); }
    Device(const Device&) = delete;
    ~Device() { cudaFree(data); }
    void upload(const std::vector<T>& src) {
        CUDA(cudaMemcpy(data, src.data(), src.size()*sizeof(T), cudaMemcpyHostToDevice));
    }
    void download(std::vector<T>& dst) const {
        CUDA(cudaMemcpy(dst.data(), data, dst.size()*sizeof(T), cudaMemcpyDeviceToHost));
    }
};

static uint32_t seed = 1;
static uint32_t draw() {
    seed = seed * 1664525u + 1013904223u;
    return seed;
}

template<class T>
void compare(const std::vector<T>& expected, const std::vector<T>& actual, std::ofstream& cpu, std::ofstream& gpu) {
    assert(expected.size() == actual.size());
    const size_t bytes = expected.size() * sizeof(T);
    assert(!memcmp(expected.data(), actual.data(), bytes));
    cpu.write((const char *)expected.data(), bytes);
    gpu.write((const char *)actual.data(), bytes);
    assert(cpu && gpu);
}

struct Module {
    CUmodule program;
    Module(const char* name, const char* ext) {
        std::string file = std::string("build/") + name + "." + ext;
        CUDA(cuModuleLoad(&program, file.c_str()));
    }
    ~Module() { CUDA(cuModuleUnload(program)); }
    CUfunction get(const char* name) const {
        CUfunction f;
        CUDA(cuModuleGetFunction(&f, program, name));
        return f;
    }
};

struct Library {
    using Fn = int (*)(const float *const *, const size_t *, size_t, float *, size_t, float *, size_t);
    Fn run;
    void *handle;
    explicit Library(const char* name) {
        auto file = std::string("build/") + name;
        auto symbol = std::string("st_tensor_") + name;
#ifdef _WIN32
        handle = LoadLibraryA((file+".dll").c_str());
        assert(handle);
        run = (Fn)GetProcAddress((HMODULE)handle,symbol.c_str());
#else
        handle = dlopen((file+".so").c_str(),RTLD_NOW | RTLD_LOCAL);
        assert(handle);
        run = (Fn)dlsym(handle,symbol.c_str());
#endif
        assert(run);
    }
    ~Library() {
#ifdef _WIN32
        assert(FreeLibrary((HMODULE)handle));
#else
        assert(dlclose(handle)==0);
#endif
    }
};

template<class F>
float time_batch(F run) {
    cudaEvent_t begin, end;
    CUDA(cudaEventCreate(&begin));
    CUDA(cudaEventCreate(&end));
    constexpr int repetitions=200;
    for (int i=0; i<16; ++i) run();
    CUDA(cudaEventRecord(begin));
    for (int i=0; i<repetitions; ++i) run();
    CUDA(cudaEventRecord(end));
    CUDA(cudaEventSynchronize(end));
    float ms;
    CUDA(cudaEventElapsedTime(&ms,begin,end));
    CUDA(cudaEventDestroy(begin));
    CUDA(cudaEventDestroy(end));
    return 1000*ms/repetitions;
}

void words(std::ofstream& cpu, std::ofstream& gpu, const char* ext) {
    Module mod("sat",ext);
    auto kernel = mod.get("st_sat");
    for (unsigned n : {1u, 97u, 65537u}) {
        const size_t size = 2u * n;
        std::vector<uint32_t> x(size), y(n + 1, 0xfeed1234), want(y);
        Device<uint32_t> in(size), out(n + 1);
        for (auto& v : x) v = draw();
        for (size_t i = 0; i < n; ++i)
            want[i] = (uint32_t)std::min<uint64_t>(0xffffffffu, (uint64_t)x[i] + x[n+i]);
        in.upload(x);
        void *args[] = {&in.data, &out.data, &n};
        for (unsigned threads : {32u, 64u, 96u, 128u, 192u, 256u, 512u, 1024u}) {
            std::fill(y.begin(), y.end(), 0xfeed1234u);
            out.upload(y);
            CUDA(cuLaunchKernel(kernel, (n + threads - 1)/threads, 1, 1,
                                threads, 1, 1, 0, nullptr, args, nullptr));
            CUDA(cudaDeviceSynchronize());
            out.download(y);
            compare(want, y, cpu, gpu);
        }
    }
}

void dense(std::ofstream& cpu, std::ofstream& gpu, const char* ext, bool timed) {
    constexpr unsigned m=129, k=131, n=137;
    Module mod("layer",ext);
    Library host("layer");
    auto kernel = mod.get("st_tensor_layer");
    std::vector<float> x(m*k), w(k*n), b(n), want(m*n+1, -42), result(m*n+1);
    Device<float> a(m*k), weight(k*n), bias(n), output(m*n+1);
    const float* args[] = {a.data, weight.data, bias.data};
    size_t counts[] = {m*k, k*n, n};
    void *p[] = {&a.data, &weight.data, &bias.data, &output.data};
    auto direct = [&] { CUDA(cuLaunchKernel(kernel, 45, 1, 1, 32, 8, 1, 0, nullptr, p, nullptr)); };
    auto legacy = [&] { CUDA(st_tensor_layer(args, counts, 3, output.data, m*n, nullptr, 0, nullptr)); };
    for (int batch = 0; batch < 3; ++batch) {
        for (auto v : {&x, &w, &b})
            for (auto& f : *v) f = (int(draw() >> 16) - 32768) / 30777.0f;
        for (unsigned i = 0; i < m; ++i)
            for (unsigned j = 0; j < n; ++j) {
                float v = 0.0f;
                for (unsigned z = 0; z < k; ++z) v += x[i*k+z]*w[z*n+j];
                want[i*n+j] = std::max(0.0f, v + b[j]);
            }
        a.upload(x);
        weight.upload(w);
        bias.upload(b);
        assert(st_tensor_layer(args, counts, 3, a.data, m*n, nullptr, 0, nullptr) == -2);
        assert(st_tensor_layer(args, counts, 3, output.data, m*n-1, nullptr, 0, nullptr) == -1);
        std::fill(result.begin(),result.end(),-42);
        output.upload(result);
        legacy();
        CUDA(cudaDeviceSynchronize());
        output.download(result);
        compare(want, result, cpu, gpu);
        std::fill(result.begin(),result.end(),-42);
        output.upload(result);
        direct();
        CUDA(cudaDeviceSynchronize());
        output.download(result);
        compare(want, result, cpu, gpu);
        if (timed) {
            float a, b;
            if (batch%2) { a = time_batch(direct); b = time_batch(legacy); }
            else { b = time_batch(legacy); a = time_batch(direct); }
            printf("layer %s %.3f us CUDA %.3f us\n",ext,a,b);
        }
        const float* inputs[] = {x.data(),w.data(),b.data()};
        std::fill(result.begin(), result.end(), -42);
        assert(host.run(inputs,counts,3,result.data(),m*n-1,nullptr,0)==-1);
        assert(host.run(inputs,counts,3,x.data(),m*n,nullptr,0)==-2);
        assert(result.front()==-42);
        CUDA(host.run(inputs,counts,3,result.data(),m*n,nullptr,0));
        compare(want,result,cpu,gpu);
    }
}

// Build bit patterns without passing signaling NaNs through host arithmetic.
void edges(std::ofstream& cpu, std::ofstream& gpu, const char* ext) {
    std::vector<uint32_t> input = {
        0, 0x80000000u, 1, 0x80000001u, 0x007fffffu, 0x00800000u,
        0x3f800000u, 0xbf800000u, 0x7f7fffffu, 0xff7fffffu, 0x7f800000u,
        0xff800000u, 0x7f800001u, 0xff800001u, 0x7fc12345u, 0xffffffffu
    };
    auto want = input;
    std::fill(want.end()-4, want.end(), 0x7fc00000u);
    Device<float> in(16), out(16);
    CUDA(cudaMemcpy(in.data, input.data(), 64, cudaMemcpyHostToDevice));
    size_t counts[] = {16};
    const float *args[] = {in.data};
    assert(st_tensor_edge(args, counts, 0, out.data, 16, nullptr, 0, nullptr) == -1);
    CUDA(st_tensor_edge(args, counts, 1, out.data, 16, nullptr, 0, nullptr));
    std::vector<uint32_t> bits(16);
    CUDA(cudaMemcpy(bits.data(), out.data, 64, cudaMemcpyDeviceToHost));
    compare(want, bits, cpu, gpu);
    Module mod("edge",ext);
    void *p[] = {&in.data, &out.data};
    CUDA(cudaMemset(out.data, 0, 64));
    CUDA(cuLaunchKernel(mod.get("st_tensor_edge"), 1,1,1, 256,1,1, 0,nullptr,p,nullptr));
    CUDA(cudaMemcpy(bits.data(), out.data, 64, cudaMemcpyDeviceToHost));
    compare(want, bits, cpu, gpu);
}

void mixed(std::ofstream& cpu, std::ofstream& gpu, const char* ext) {
    Module mod("mixed",ext);
    Device<float> a(2), b(3), out(2), scratch(15);
    a.upload({1,3});
    b.upload({1,2,5});
    out.upload({0,-1});
    scratch.upload(std::vector<float>(15,-7));
    void *p[] = {&a.data, &b.data, &out.data, &scratch.data};
    for (int i=0; i<4; ++i) {
        std::string name = "st_tensor_mixed";
        if (i < 3) name += "_" + std::to_string(i);
        CUDA(cuLaunchKernel(mod.get(name.c_str()), 1,1,1, i==1 ? 32 : 256, i==1 ? 8 : 1, 1, 0, nullptr, p, nullptr));
    }
    CUDA(cudaDeviceSynchronize());
    std::vector<float> data(2), guard(15);
    out.download(data);
    scratch.download(guard);
    assert(guard.back() == -7);
    compare(std::vector<float>{32,-1}, data, cpu, gpu);
    Library host("mixed");
    const float x[] = {1,3}, y[] = {1,2,5};
    const float* args[] = {x,y};
    size_t counts[] = {2,3};
    data[0] = -1;
    std::fill(guard.begin(),guard.end(),-7);
    assert(host.run(args,counts,2,data.data(),1,guard.data(),13)==-1);
    assert(host.run(args,counts,2,guard.data(),1,guard.data(),14)==-2);
    assert(data[0]==-1);
    CUDA(host.run(args,counts,2,data.data(),1,guard.data(),14));
    compare(std::vector<float>{32,-1}, data, cpu, gpu);
    assert(std::all_of(guard.begin(),guard.end(),[](float x) {return x==-7;}));
}

int main(int argc, char** argv) {
    assert(argc == 2);
    CUDA(cudaSetDevice(0));
    std::ofstream cpu("reference.bin", std::ios::binary);
    std::ofstream gpu(std::string("trial") + argv[1] + ".bin", std::ios::binary);
    for (auto ext : {"ptx","cubin"}) {
        seed = 1;
        words(cpu, gpu, ext);
        edges(cpu, gpu, ext);
        mixed(cpu, gpu, ext);
        dense(cpu, gpu, ext, std::string(argv[1])!="test");
    }
    cpu.close();
    gpu.close();
    assert(cpu && gpu);
    printf("PTX, cubin, binary32 edges, mixed schedule and tiled dense layer passed\n");
}
