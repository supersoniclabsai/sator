# Binary64 kernel observations

A kernel uses a 64-bit register for a double. The two-word transport order is low word first. A GPU tuple field at plane `p` uses planes `p` and `p+1`. With `n` active lanes, lane `i` writes word slots `p*n+i` and `(p+1)*n+i`. These addresses must be distinct, in range and observable in that order. The caller must allocate the full set of planes and must check the lane count and address arithmetic before launch.

A bit observation maps any exponent of 2047 with nonzero fraction to the positive quiet NaN `0x7ff8000000000000`. Other patterns, including signed zeros and infinities, survive unchanged. Splitting and reassembling a raw value is lossless before observation. After observation, repeating the operation is idempotent.

The [Lean model](../proof/Binary64.lean) compares shift-and-mask host operations to concatenation and extraction of device words. It assumes the IEEE binary64 classification of bit patterns. It does not establish IEEE arithmetic, compiler flags, GPU driver behavior or successful execution on physical hardware. The [kernel tests](../tests/f64.rs) exercise selected arithmetic results on the CPU and inspect the emitted device code.
