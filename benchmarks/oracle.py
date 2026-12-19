"""Independent reference sums. Only this checker reuses repeated periods."""

from functools import lru_cache
import struct


_WORD = struct.Struct("<I")
_FLOAT = struct.Struct("<f")


def f32(value):
    return _FLOAT.unpack(_FLOAT.pack(value))[0]


def dot(i, n, s):
    a = 37 * i + s
    b = (13 * i) ^ (s // 65536)
    return sum(((a + 109 * j) // 8 % 256) * ((b + 47 * j) % 256) for j in range(n))


def nearest(i, n, s):
    x = (i * 37 + s) % 4096
    y = ((i * 83 // 16) ^ (s // 65536)) % 4096
    return min(
        ((x - (113 * j + s // 256) % 4096) ** 2 +
         (y - (67 * j + s) % 4096) ** 2 for j in range(n)),
        default=2**32 - 1,
    )


def spring(i, n, s):
    x = (17 * i + s) % 65536 / 32768 - 1
    v = ((29 * i) ^ (s // 65536)) % 256 / 4096 - 1 / 32
    for _ in range(n):
        v = f32(f32(v - f32(x / 64)) * (255 / 256))
        x = f32(x + v)
    return _WORD.unpack(_FLOAT.pack(x))[0]


@lru_cache(maxsize=None)
def expected(case, groups, steps, seed):
    """Calculate in unbounded integers, reducing the final checksum to U32."""
    row = {"dot": dot, "nearest": nearest, "spring": spring}[case]

    def prefix(length):
        return sum((2 * i + 1) * row(i, steps, seed) for i in range(length))

    copies, tail = divmod(groups * 64, 65536)
    total = prefix(tail)
    if copies:
        total += copies * prefix(65536)
    return total % 2**32
