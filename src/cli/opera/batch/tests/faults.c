int main(void) {
    uint32_t src[] = {23, 89, 0, 1}, dst[] = {97, 98};
    assert(ST_ENTRY(NULL, 0, NULL, 0) == 0);
    assert(ST_ENTRY(src, 4, src+2, 2) == -2);
    assert(ST_ENTRY(src, 2, dst, 2) == -1);
    assert(ST_ENTRY(NULL, 4, dst, 2) == -1);
    src[3] = 2;
    assert(ST_ENTRY(src, 4, dst, 2) == -1);
    src[3] = 1;
    assert(!steps);
    assert(ST_ENTRY(src, 4, dst, 2) == 0);
    assert(!busy && !live && dst[0] == 0 && dst[1] == 1);
    int total = steps;
    dst[0] = 97;
    dst[1] = 98;
    for (fail_at = 1; fail_at <= total; ++fail_at) {
        steps = 0;
        assert(ST_ENTRY(src, 4, dst, 2) == FAILURE);
        assert(!busy && !live && dst[0] == 97 && dst[1] == 98);
    }
    fail_at = 0;
    bad_bool = 1;
    assert(ST_ENTRY(src, 4, dst, 2) == -4);
    bad_bool = 0;
    mismatch = 1;
    assert(ST_ENTRY(src, 4, dst, 2) == CUDA_ERROR_INVALID_CONTEXT);
    assert(!busy && !live && dst[0] == 97 && dst[1] == 98);
    return 0;
}
