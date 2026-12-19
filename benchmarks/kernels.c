#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t dot(uint32_t group, uint32_t steps, uint32_t seed) {
    uint32_t total = 0;
    for (uint32_t lane = 0; lane < 64; ++lane) {
        uint32_t row = (group * 64 + lane) & 65535;
        uint32_t a = row * 37 + seed;
        uint32_t b = (row * 13) ^ (seed >> 16);
        uint32_t score = 0;
        for (uint32_t j = 0; j < steps; ++j) {
            uint32_t x = ((a + j * 109) >> 3) & 255;
            uint32_t y = (b + j * 47) & 255;
            score += x * y;
        }
        total += score * (2 * row + 1);
    }
    return total;
}

static uint32_t nearest(uint32_t group, uint32_t steps, uint32_t seed) {
    uint32_t total = 0;
    for (uint32_t lane = 0; lane < 64; ++lane) {
        uint32_t row = (group * 64 + lane) & 65535;
        uint32_t x = (row * 37 + seed) & 4095;
        uint32_t y = (((row * 83) >> 4) ^ (seed >> 16)) & 4095;
        uint32_t best = UINT32_MAX;
        for (uint32_t j = 0; j < steps; ++j) {
            uint32_t dx = x - ((j * 113 + (seed >> 8)) & 4095);
            uint32_t dy = y - ((j * 67 + seed) & 4095);
            uint32_t dist = dx * dx + dy * dy;
            if (dist < best) best = dist;
        }
        total += best * (2 * row + 1);
    }
    return total;
}

static uint32_t spring(uint32_t group, uint32_t steps, uint32_t seed) {
    uint32_t total = 0;
    for (uint32_t lane = 0; lane < 64; ++lane) {
        uint32_t row = (group * 64 + lane) & 65535;
        float x = (float)((row * 17 + seed) & 65535) * 0x1p-15f - 1.0f;
        float v = (float)(((row * 29) ^ (seed >> 16)) & 255) * 0x1p-12f - 0.03125f;
        for (uint32_t j = 0; j < steps; ++j) {
            v = (v - x * 0.015625f) * 0.99609375f;
            x += v;
        }
        uint32_t bits;
        _Static_assert(sizeof(bits) == sizeof(x), "requires binary32");
        memcpy(&bits, &x, sizeof(bits));
        total += bits * (2 * row + 1);
    }
    return total;
}

static uint32_t word(const char *text) {
    char *end;
    errno = 0;
    unsigned long value = strtoul(text, &end, 10);
    if (errno || *text < '0' || *text > '9' || *end || value > UINT32_MAX) exit(2);
    return (uint32_t)value;
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    uint32_t (*work)(uint32_t, uint32_t, uint32_t);
    if (strcmp(argv[1], "dot") == 0) work = dot;
    else if (strcmp(argv[1], "nearest") == 0) work = nearest;
    else if (strcmp(argv[1], "spring") == 0) work = spring;
    else return 2;
    uint32_t groups = word(argv[2]), steps = word(argv[3]), seed = word(argv[4]);
    uint32_t total = 0;
    #pragma omp parallel for schedule(static) reduction(+:total)
    for (uint32_t g = 0; g < groups; ++g) total += work(g, steps, seed);
    printf("%" PRIu32 "\n", total);
    return 0;
}
