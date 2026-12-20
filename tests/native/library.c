#include <stdint.h>
#include <stdio.h>

uint32_t st_mix(uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t,
                uint32_t, uint32_t, uint32_t);

int main(void) {
    for (uint32_t i = 0; i < 65536; ++i) {
        uint32_t x = i * 65537u;
        uint32_t expected = x ? (x * 9 + 42) : 0;
        if (st_mix(x, 2, 3, 4, 5, 6, 7, x, x) != expected) {
            fprintf(stderr, "C ABI failed at %u\n", i);
            return 1;
        }
    }
    return 0;
}
