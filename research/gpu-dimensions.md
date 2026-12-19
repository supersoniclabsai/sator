# Checked dimensions in GPU kernels

## Goal and boundary

An AI kernel can flatten a matrix to `rows * width` words and use a parallel worker for every row. The [dependent type checker](dependent-types.md) justifies addressing a cell only when the product is exact. Performing that multiplication as ordinary data arithmetic wraps at 32 bits. Keep that behavior for data, and check the mathematical product at the entry of every method that declares it in a type. Match the [native entry checks](../src/kernel/rust.rs) for each sum and product in the type, including those nested under a multiplication by zero.

A GPU program has a host entry and a set of device workers. The host can call methods without launching a worker. A helper can be called under a conditional on the device. A dimension can depend on a lane or on a view passed to that helper. Checking only captured arguments at launch misses some of these checks. Running all the checks eagerly also changes the behavior of a program with an empty launch or an untaken branch.

## Where checks run

* Check host methods after binding the inputs and before the body in both CUDA C++ and the driver-based host. For host vectors check that a length used in a computation fits in a word before narrowing it.
* In a worker or helper, run the checks at its own entry, after binding the parameters. Device view lengths and indices are unsigned words. Keep the existing guard on lanes outside the launch count. Run no checks for unused lanes, unselected branches or helpers after a failed call.
* Preserve the checks in each PTX inlining and private storage pass. Keep the restrictions on recursive transformations that skip method entries. Enforce the ordinary register, code size and dispatch limits. A generated PTX worker covers the device part only. A raw launcher remains responsible for well-typed captures, view lengths, capacities and the host portion of the program.

For example, if two plain word arguments are both 65,536, their product as a launch count is zero. A plain wrapper can submit an empty map without entering a worker. A wrapper itself declaring that product as its result length must fail before computing the launch count.

## Arithmetic

Use the [PTX integer instructions](https://docs.nvidia.com/cuda/parallel-thread-execution/#integer-arithmetic-instructions) and [comparison instructions](https://docs.nvidia.com/cuda/parallel-thread-execution/#comparison-and-selection-instructions). Evaluate children from left to right. Only the successful result of a child may enter its parent.

| Operation on word inputs | Direct PTX | CUDA C++ and driver host |
| --- | --- | --- |
| Addition | `add.u32` then unsigned carry test against the first operand | Widen before addition and compare with the largest word |
| Multiplication | `mul.wide.u32` then compare the 64-bit product with the largest word | Widen before multiplication and compare with the largest word |

For two words, the sum and product both fit in an unsigned 64-bit temporary. An unsigned sum wraps exactly when its low word is below the first operand. Check each operation in the source tree even if an algebraic simplification would produce a representable final value.

## Failure propagation

Keep the [worker ABI](worker-ptx.md) and the single status word. A host failure raises a dimension error. A failing device invocation terminates the lane and reports code 3. Existing index and division failures report 1 and 2. Use the same [maximum reduction](../proof/KernelCuda.lean) for all three codes. A dimension failure therefore survives reports in any order. The host must observe the status before using the result, including a retained array passed directly to another worker and an input to a device reduction. Returning a partially computed result is not permitted.

The first failure stops that lane. For instance, an out-of-range load in a call argument prevents entry into the callee, even when the callee's dimension would overflow. Across lanes, the largest reported code wins. The worker passes the same status pointer regardless of the number or complexity of the checked expressions. No additional kernel launch or transfer is needed.

The [Lean model](../proof/GpuDimensions.lean) compares local arithmetic and whole dimension trees with checked evaluation. It models active calls, failure propagation and result publication. The compiler, worker plan, supplied parameter contracts, device instructions, driver synchronization, allocations and transfers are trusted. The model does not verify the machine binary.

## Validation

Compare native CPU, direct PTX and CUDA C++ for matrices, sums and products at the word boundary, captured lengths, invocation-dependent failures, empty and partially filled blocks, untaken calls and intermediates that overflow under multiplication by zero. Include results crossing the 4,096-element reduction threshold and an array retained on the GPU. Require a failing program to return an error with no output. Inspect new assembly, verify unaffected emissions and check device memory accesses on physical hardware.
