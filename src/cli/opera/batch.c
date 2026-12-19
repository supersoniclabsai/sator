/* Scalar device ABI. Inputs are columns of 32-bit words.
   ST_ENTRY, st_kernel, st_arity, st_bits, st_output_bit and st_image
   are emitted from one checked signature and its assembled module. */
#include <cuda.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(sizeof(uintptr_t) == 8 && sizeof(size_t) == 8 &&
               sizeof(CUdeviceptr) == 8, "64-bit host and device required");

static int st_range(const uint32_t *p, size_t bytes) {
    uintptr_t a = (uintptr_t)p;
    return a != 0 && a % 4 == 0 && bytes <= UINTPTR_MAX - a;
}

static void st_record(int *code, CUresult result) {
    if (*code == 0 && result != CUDA_SUCCESS) *code = (int)result;
}

#define ST_CHECK(expr) do { \
    CUresult e = (expr); \
    if (e != CUDA_SUCCESS) { code = (int)e; goto cleanup; } \
} while (0)

enum st_resource { ST_NONE, ST_PRIMARY, ST_PUSHED, ST_MODULE, ST_ARENA };

#if defined(_WIN32)
__declspec(dllexport)
#elif defined(__GNUC__)
__attribute__((visibility("default")))
#endif
int ST_ENTRY(const uint32_t *inputs, size_t input_words, uint32_t *output, size_t n) {
    /* st_arity <= 2^20. Check n before forming any product. */
    if (n > UINT32_MAX || input_words != st_arity * n) return -1;
    if (n == 0) return 0;
    const uint32_t one = 1;
    const size_t in = input_words * sizeof(uint32_t);
    const size_t out = n * sizeof(uint32_t);
    if (*(const unsigned char *)&one != 1 || !st_range(output, out) ||
        (in && !st_range(inputs, in))) return -1;
    uintptr_t a = (uintptr_t)inputs, b = (uintptr_t)output;
    if (in && a < b + out && b < a + in) return -2;
    for (size_t i = 0; i < st_arity; ++i) {
        if (!st_bits[i]) continue;
        for (size_t j = 0; j < n; ++j) {
            if (inputs[i * n + j] > 1u) return -1;
        }
    }

    uint32_t *candidate = malloc(out);
    if (!candidate) return -3;
    int code = 0, pending = 0;
    enum st_resource held = ST_NONE;
    CUdevice device = 0;
    CUcontext context = NULL, popped = NULL;
    CUmodule module = NULL;
    CUfunction kernel = NULL;
    CUdeviceptr arena = 0, result = 0;
    uint32_t count = (uint32_t)n;
    void *args[] = {&arena, &result, &count};
    ST_CHECK(cuInit(0));
    ST_CHECK(cuDeviceGet(&device, 0));
    ST_CHECK(cuDevicePrimaryCtxRetain(&context, device));
    held = ST_PRIMARY;
    ST_CHECK(cuCtxPushCurrent(context));
    held = ST_PUSHED;
    ST_CHECK(cuModuleLoadData(&module, st_image));
    held = ST_MODULE;
    ST_CHECK(cuModuleGetFunction(&kernel, module, st_kernel));
    ST_CHECK(cuMemAlloc(&arena, in + out));
    held = ST_ARENA;
    if (!arena || arena % 4 || arena > UINT64_MAX - (in + out)) {
        code = (int)CUDA_ERROR_INVALID_VALUE;
        goto cleanup;
    }
    result = arena + in;
    pending = 1;
    if (in) ST_CHECK(cuMemcpyHtoD(arena, inputs, in));
    ST_CHECK(cuLaunchKernel(kernel, (unsigned int)((n + 127) / 128), 1, 1,
                            128, 1, 1, 0, NULL, args, NULL));
    ST_CHECK(cuMemcpyDtoH(candidate, result, out));
    pending = 0;
    if (st_output_bit) {
        for (size_t j = 0; j < n; ++j) {
            if (candidate[j] > 1u) { code = -4; break; }
        }
    }

cleanup:
    if (pending) st_record(&code, cuStreamSynchronize(NULL));
    if (held >= ST_ARENA) st_record(&code, cuMemFree(arena));
    if (held >= ST_MODULE) st_record(&code, cuModuleUnload(module));
    if (held >= ST_PUSHED) {
        st_record(&code, cuCtxPopCurrent(&popped));
        if (!code && popped != context) st_record(&code, CUDA_ERROR_INVALID_CONTEXT);
    }
    if (held >= ST_PRIMARY) st_record(&code, cuDevicePrimaryCtxRelease(device));
    if (!code) memcpy(output, candidate, out);
    free(candidate);
    return code;
}

#undef ST_CHECK
