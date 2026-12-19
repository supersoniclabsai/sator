/* Model a single in-order stream and fail any one API call. */
#include <assert.h>
#include <stdint.h>
#include <string.h>
typedef int CUresult;
typedef int CUdevice;
typedef void *CUcontext;
typedef void *CUmodule;
typedef void *CUfunction;
typedef uint64_t CUdeviceptr;
enum { CUDA_SUCCESS = 0, CUDA_ERROR_INVALID_VALUE = 1, CUDA_ERROR_INVALID_CONTEXT = 201, FAILURE = 31 };
static int steps, fail_at, live, busy, bad_bool, mismatch;
static uint32_t storage[6];

static int call(void) {
    return ++steps == fail_at ? FAILURE : 0;
}
static int acquire(int depth) {
    assert(live + 1 == depth);
    if (call()) return FAILURE;
    live = depth;
    return 0;
}
static int release(int depth) {
    assert(!busy && live == depth);
    --live;
    return call();
}

#define cuInit(z) call()
#define cuDeviceGet(p,i) (*(p) = (i), call())
#define cuDevicePrimaryCtxRetain(c,d) (assert((d) == 0), *(c) = storage, acquire(1))
#define cuCtxPushCurrent(c) (assert((c) == storage), acquire(2))
#define cuModuleLoadData(m,i) (assert((i)[0] == 2), *(m) = storage, acquire(3))
#define cuModuleGetFunction(k,m,name) (assert((m) && !strcmp(name,"st_pick")), *(k) = storage, call())
#define cuMemAlloc(p,n) (assert((n) == sizeof(storage)), *(p) = (uintptr_t)storage, acquire(4))
#define cuMemcpyHtoD(p,h,n) (assert((n) == 16), memcpy((void *)(p),(h),(n)), busy = 1, call())
#define cuLaunchKernel(k,x,y,z,w,h,d,s,t,a,b) (assert((k) && (x) == 1 && (w) == 128), launch(a))
#define cuMemcpyDtoH(p,a,n) download(p,a,n)
#define cuStreamSynchronize(s) (busy = 0, call())
#define cuMemFree(p) (assert((p) == (uintptr_t)storage), release(4))
#define cuModuleUnload(m) (assert((m) == storage), release(3))
#define cuCtxPopCurrent(c) (*(c) = mismatch ? NULL : storage, release(2))
#define cuDevicePrimaryCtxRelease(d) (assert((d) == 0), release(1))

static int launch(void **args) {
    assert(busy && *(uint32_t *)args[2] == 2);
    assert(*(CUdeviceptr *)args[0] == (uintptr_t)storage);
    assert(*(CUdeviceptr *)args[1] == (uintptr_t)(storage+4));
    storage[4] = bad_bool ? 7 : storage[2];
    storage[5] = storage[3];
    return call();
}

static int download(void *dst, CUdeviceptr address, size_t n) {
    assert(busy && n == 8);
    if (call()) return FAILURE;
    memcpy(dst, (void *)address, n);
    busy = 0;
    return 0;
}
